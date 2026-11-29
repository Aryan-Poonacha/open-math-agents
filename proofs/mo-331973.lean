import OMAStatements.S_mo_331973

namespace OMA.S_mo_331973
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

private structure Support (X : TopCat.{0}) where
  mem : Opens X → Prop
  down : ∀ {U V}, U ≤ V → mem V → mem U
  glue : ∀ (ι : Type) (U : ι → Opens X), iSup U = ⊤ → (∀ i, mem (U i)) → mem ⊤

variable {X : TopCat.{0}}

private def Support.obj (P : Support X) : WeakSheaves X where
  obj := {
    obj := fun U => PLift (P.mem U.unop)
    map := fun f => ↾fun x => ⟨P.down f.unop.le x.down⟩ }
  property := by
    intro ι U cover s _
    exact ⟨⟨P.glue ι U cover (fun i => (s i).down)⟩,
      fun _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

private def inc (P Q : Support X) (h : ∀ U, P.mem U → Q.mem U) : P.obj ⟶ Q.obj :=
  ObjectProperty.homMk {app := fun U => ↾fun x => ⟨h U.unop x.down⟩}

private theorem subhom {A : WeakSheaves X} {P : Support X} (f g : A ⟶ P.obj) : f = g := by
  ext U x
  exact Subsingleton.elim (α := PLift (P.mem U.unop)) _ _

private theorem submono {P : Support X} {A : WeakSheaves X} (f : P.obj ⟶ A) : Mono f :=
  ⟨fun _ _ _ => subhom _ _⟩

private theorem interPb (P Q K T : Support X) (hk : ∀ U, K.mem U ↔ P.mem U ∧ Q.mem U)
    (kp : K.obj ⟶ P.obj) (kq : K.obj ⟶ Q.obj) (pt : P.obj ⟶ T.obj) (qt : Q.obj ⟶ T.obj) :
    IsPullback kp kq pt qt := by
  refine IsPullback.of_isLimit' ⟨subhom _ _⟩ ?_
  refine PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_
  · intro s
    refine ObjectProperty.homMk (P := Weak X) (X := s.pt) (Y := K.obj) ?_
    exact {app := fun U => ↾fun x =>
      ⟨(hk U.unop).2 ⟨(s.fst.hom.app U x).down, (s.snd.hom.app U x).down⟩⟩}
  all_goals intros; apply subhom

private def principal (V : Opens X) : Support X where
  mem U := U ≤ V
  down := le_trans
  glue ι U h e := by rw [← h]; exact iSup_le e

private def fork (a b : Opens X) (hne : a ⊔ b ≠ ⊤) : Support X where
  mem U := U ≤ a ∨ U ≤ b
  down h := Or.imp (le_trans h) (le_trans h)
  glue ι U h e := by
    apply False.elim ∘ hne
    apply top_unique
    rw [← h]
    exact iSup_le fun i => (e i).elim (fun j => j.trans le_sup_left) (fun j => j.trans le_sup_right)

private def pick (U : Opens X) : (principal U).obj.obj.obj (op U) := ⟨le_rfl⟩

private def toTop (U : Opens X) := inc (principal U) (principal ⊤) fun _ _ => le_top

private theorem sep {ι : Type} (U : ι → Opens X) (hu : iSup U = ⊤) {F : WeakSheaves X}
    (f g : (principal ⊤).obj ⟶ F) (e : ∀ i, toTop (U i) ≫ f = toTop (U i) ≫ g) : f = g := by
  let x := f.hom.app (op ⊤) (pick ⊤)
  let y := g.hom.app (op ⊤) (pick ⊤)
  let r (V : Opens X) := (homOfLE (le_top : V ≤ ⊤)).op
  have rest (l : (principal ⊤).obj ⟶ F) (V : Opens X) :
      F.obj.map (r V) (l.hom.app (op ⊤) (pick ⊤)) = l.hom.app (op V) ⟨le_top⟩ :=
    (ConcreteCategory.congr_hom (l.hom.naturality (r V)) (pick ⊤)).symm
  have agree (i : ι) : F.obj.map (r (U i)) x = F.obj.map (r (U i)) y := by
    rw [show x = _ from rfl, show y = _ from rfl, rest, rest]
    exact congrArg (fun k : (principal (U i)).obj ⟶ F => k.hom.app (op (U i)) (pick (U i))) (e i)
  have compat (i j : ι) : F.obj.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (F.obj.map (r (U i)) x) =
      F.obj.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (F.obj.map (r (U j)) x) := by
    simp only [← Functor.map_comp_apply]
    rfl
  obtain ⟨t, _, uniq⟩ := F.property ι U hu _ compat
  have eqxy : x = y := (uniq x (fun _ => rfl)).trans (uniq y (fun i => (agree i).symm)).symm
  ext V v
  obtain ⟨V⟩ := V
  exact (rest f V).symm.trans ((congrArg (F.obj.map (r V)) eqxy).trans (rest g V))
private theorem restriction (c : Subobject.Classifier (WeakSheaves X)) (D E : Support X)
    (d : D.obj ⟶ (principal ⊤).obj) (e : E.obj ⟶ (principal ⊤).obj) [Mono d] [Mono e]
    (V : Opens X) (agree : ∀ W, W ≤ V → (D.mem W ↔ E.mem W)) :
    toTop V ≫ c.χ d = toTop V ≫ c.χ e := by
  let K : Support X := {
    mem := fun W => W ≤ V ∧ D.mem W
    down := fun h ⟨a,b⟩ => ⟨h.trans a,D.down h b⟩
    glue := fun ι U h a => ⟨(principal V).glue ι U h (fun i => (a i).1),
      D.glue ι U h (fun i => (a i).2)⟩ }
  let k := inc K (principal V) (fun _ a => a.1)
  haveI : Mono k := submono k
  let ld := inc K D (fun _ a => a.2)
  let le := inc K E (fun W a => (agree W a.1).1 a.2)
  have pd := interPb (principal V) D K (principal ⊤) (fun _ => Iff.rfl) k ld (toTop V) d
  have pe := interPb (principal V) E K (principal ⊤)
    (fun W => and_congr_right (fun h => agree W h)) k le (toTop V) e
  exact (c.uniq k (pd.paste_vert (c.isPullback d))).trans (c.uniq k (pe.paste_vert (c.isPullback e))).symm

private theorem impossible {ι : Type} (U : ι → Opens X) (hu : iSup U = ⊤)
    (D E : Support X) (h : ∀ i W, W ≤ U i → (D.mem W ↔ E.mem W))
    (V : Opens X) (hd : D.mem V) (he : ¬ E.mem V) : ¬ HasSubobjectClassifier (WeakSheaves X) := by
  rintro ⟨⟨c⟩⟩
  let d := inc D (principal ⊤) (fun _ _ => le_top)
  let e := inc E (principal ⊤) (fun _ _ => le_top)
  haveI : Mono d := submono d
  haveI : Mono e := submono e
  have eq := sep U hu (c.χ d) (c.χ e) (fun i => restriction c D E d e (U i) (h i))
  let k := (c.isPullback e).lift d (c.χ₀ D.obj) (by rw [← eq]; exact (c.isPullback d).w)
  exact he (k.hom.app (op V) ⟨hd⟩).down

end OMA.S_mo_331973

open CategoryTheory TopologicalSpace OMA.S_mo_331973 in
theorem OMA.solution : type_of% @OMA.S_mo_331973.main := by
  intro ht
  letI : TopologicalSpace (Fin 3) := ⊥
  let X := TopCat.of (Fin 3)
  let U (i : Fin 3) : Opens X := ⟨{i}, by trivial⟩
  have hu : iSup U = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, rfl⟩
  let V := U 0 ⊔ U 1
  have hv : V ≠ ⊤ := by
    intro e
    have H : (2 : Fin 3) ∈ V := e ▸ Set.mem_univ _
    change (2 : Fin 3) = 0 ∨ 2 = (1 : Fin 3) at H
    rcases H with H|H <;> exact absurd H (by decide)
  let D := principal V
  let E := fork (U 0) (U 1) hv
  obtain ⟨_, _, c⟩ := ht X
  apply impossible U hu D E ?_ V le_rfl ?_ c
  · intro i W h
    change (W ≤ U 0 ⊔ U 1) ↔ W ≤ U 0 ∨ W ≤ U 1
    refine ⟨fun hw => ?_, fun e => e.elim (fun j => j.trans le_sup_left) (fun j => j.trans le_sup_right)⟩
    fin_cases i
    · exact Or.inl h
    · exact Or.inr h
    · left
      intro x hx
      have hx2 : x = 2 := h hx
      have hx01 : x = 0 ∨ x = 1 := hw hx
      subst x
      rcases hx01 with H|H <;> exact absurd H (by decide)
  · change ¬ (V ≤ U 0 ∨ V ≤ U 1)
    rintro (e|e)
    · have : (1 : Fin 3) = 0 := e (show (1 : Fin 3) ∈ V from Or.inr rfl)
      exact absurd this (by decide)
    · have : (0 : Fin 3) = 1 := e (show (0 : Fin 3) ∈ V from Or.inl rfl)
      exact absurd this (by decide)
