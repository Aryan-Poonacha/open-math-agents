import OMAStatements.S_mo_255629
/-!
Alexander Körschgen observed on 2016-11-28 that the four-point answer
fails weak Hausdorffness. The two-limit-point construction below is
this submission's own answer and argument.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace TwoLimits

abbrev Grid := ℕ × ℕ
def X := Bool × Option Grid
def tip (b : Bool) : X := (b, none)
def dot (b : Bool) (p : Grid) : X := (b, some p)

def rows (s : Set Grid) := (Prod.fst '' s).Finite
def thin (s : Set Grid) := ∀ n : ℕ, {j : ℕ | (n,j) ∈ s}.Finite
def small (b c : Bool) (s : Set Grid) := if b = c then rows s else thin s

theorem rows_mono {s t : Set Grid} (h : s ⊆ t) (ht : rows t) : rows s :=
  ht.subset (image_mono h)

theorem thin_mono {s t : Set Grid} (h : s ⊆ t) (ht : thin t) : thin s :=
  fun n => (ht n).subset (fun _ hi => h hi)

theorem small_mono {b c : Bool} {s t : Set Grid} (h : s ⊆ t) (ht : small b c t) :
    small b c s := by
  unfold small at *
  split_ifs at * <;> first | exact rows_mono h ht | exact thin_mono h ht

theorem small_finite (b c : Bool) {s : Set Grid} (hs : s.Finite) : small b c s := by
  unfold small
  split_ifs
  · exact hs.image _
  · intro n
    exact hs.preimage (fun _ _ _ _ eq => (Prod.mk.inj eq).2)

theorem small_union {b c : Bool} {s t : Set Grid} (hs : small b c s) (ht : small b c t) :
    small b c (s ∪ t) := by
  unfold small at *
  split_ifs at *
  · simpa [rows, image_union] using (Set.Finite.union hs ht)
  · exact fun n => (hs n).union (ht n)

theorem rows_thin {s t : Set Grid} (hs : rows s) (ht : thin t) : (s ∩ t).Finite := by
  apply Finite.of_finite_fibers Prod.fst (hs.subset (image_mono inter_subset_left))
  intro n _
  apply ((ht n).image (fun j => (n,j))).subset
  rintro ⟨a,b⟩ ⟨⟨_, hab⟩, h⟩
  change a = n at h
  subst a
  exact ⟨b, hab, rfl⟩

theorem polar_rows (s : Set Grid) (h : ∀ t : Set Grid, thin t → (s ∩ t).Finite) : rows s := by
  classical
  let f (n : ℕ) := if e : ∃ j, (n,j) ∈ s then e.choose else 0
  let t : Set Grid := {p | p.2 = f p.1}
  have ht : thin t := fun n => (finite_singleton (f n)).subset (fun _ hj => hj)
  apply ((h t ht).image Prod.fst).subset
  rintro n ⟨⟨a,b⟩, hab, rfl⟩
  have hh : ∃ j, (a,j) ∈ s := ⟨b,hab⟩
  exact ⟨(a, f a), ⟨by simpa [f,hh] using hh.choose_spec, rfl⟩, rfl⟩

theorem polar_thin (s : Set Grid) (h : ∀ t : Set Grid, rows t → (s ∩ t).Finite) : thin s := by
  intro n
  let t : Set Grid := {p | p.1 = n}
  have ht : rows t := (finite_singleton n).subset (by rintro _ ⟨p,hp,rfl⟩; exact hp)
  apply ((h t ht).image Prod.snd).subset
  intro j hj
  exact ⟨(n,j), ⟨hj,rfl⟩, rfl⟩

theorem small_inter {b c : Bool} {s t : Set Grid} (hs : small b c s) (ht : small (!b) c t) :
    (s ∩ t).Finite := by
  cases b <;> cases c <;> simp [small] at hs ht <;>
    first | exact rows_thin hs ht | simpa [inter_comm] using rows_thin ht hs

theorem polar {b c : Bool} {s : Set Grid} (h : ∀ t, small (!b) c t → (s ∩ t).Finite) :
    small b c s := by
  cases b <;> cases c <;> simp [small] at * <;>
    first | exact polar_rows _ h | exact polar_thin _ h

abbrev top : TopologicalSpace X where
  IsOpen u := ∀ b, tip b ∈ u → ∀ c, small b c {p | dot c p ∉ u}
  isOpen_univ := fun b _ c => small_finite _ _ (by simp)
  isOpen_inter := by
    intro u v hu hv b hb c
    apply small_mono _ (small_union (hu b hb.1 c) (hv b hb.2 c))
    classical
    intro p hp
    exact not_and_or.mp hp
  isOpen_sUnion := by
    rintro S h b ⟨u, hu, hb⟩ c
    exact small_mono (fun _ hp hf => hp ⟨u,hu,hf⟩) (h u hu b hb c)

local instance : TopologicalSpace X := top

theorem dot_open (b : Bool) (p : Grid) : IsOpen ({dot b p} : Set X) := by
  intro c hc
  cases hc

theorem closed_iff (s : Set X) : IsClosed s ↔ ∀ b, tip b ∉ s → ∀ c, small b c (dot c ⁻¹' s) := by
  rw [← isOpen_compl_iff]
  change (∀ b, tip b ∉ s → ∀ c, small b c {p | ¬ dot c p ∉ s}) ↔ _
  simp only [not_not]
  rfl

theorem ne_t2 : ¬ T2Space X := by
  intro ht
  obtain ⟨u,v,hu,hv,ha,hb,hd⟩ := t2_separation (show tip false ≠ tip true by intro h; cases h)
  have hrow : rows {p | dot false p ∉ u} := hu false ha false
  have hthin : thin {p | dot false p ∉ v} := hv true hb false
  obtain ⟨n, hn⟩ := hrow.exists_notMem
  obtain ⟨j, hj⟩ := (hthin n).exists_notMem
  have h₁ : dot false (n,j) ∈ u := by
    by_contra h
    exact hn ⟨(n,j), h, rfl⟩
  exact Set.disjoint_left.mp hd h₁ (not_not.mp hj)

theorem compact_X : CompactSpace X := by
  classical
  constructor
  apply isCompact_of_finite_subcover
  intro ι U hu hc
  obtain ⟨i₀, h₀⟩ := mem_iUnion.mp (hc (mem_univ (tip false)))
  obtain ⟨i₁, h₁⟩ := mem_iUnion.mp (hc (mem_univ (tip true)))
  let missing (b : Bool) := {p : Grid | dot b p ∉ U i₀} ∩ {p | dot b p ∉ U i₁}
  have hf (b : Bool) : (missing b).Finite :=
    small_inter (b := false) (c := b) (hu i₀ false h₀ b) (hu i₁ true h₁ b)
  let R := dot false '' missing false ∪ dot true '' missing true
  have hr : R.Finite := ((hf false).image _).union ((hf true).image _)
  obtain ⟨t,ht⟩ := hr.isCompact.elim_finite_subcover U hu (Subset.trans (subset_univ _) hc)
  refine ⟨insert i₀ (insert i₁ t), ?_⟩
  intro x _
  by_cases ha : x ∈ U i₀
  · exact mem_iUnion₂.mpr ⟨i₀, by simp, ha⟩
  by_cases hb : x ∈ U i₁
  · exact mem_iUnion₂.mpr ⟨i₁, by simp, hb⟩
  have hx : x ∈ R := by
    rcases x with ⟨b, _ | p⟩
    · cases b
      · exact (ha h₀).elim
      · exact (hb h₁).elim
    · cases b
      · exact Or.inl ⟨p, ⟨ha,hb⟩, rfl⟩
      · exact Or.inr ⟨p, ⟨ha,hb⟩, rfl⟩
  obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp (ht hx)
  exact mem_iUnion₂.mpr ⟨i, by simp [hi], hm⟩

theorem dot_inj (c : Bool) : Function.Injective (dot c) := by
  intro p q he
  exact Option.some.inj (congrArg (fun x : X => x.2) he)

theorem compact_closed {K : Set X} (hk : IsCompact K) : IsClosed K := by
  classical
  apply (closed_iff _).mpr
  intro b hb c
  apply polar
  intro t ht
  let A := insert (tip b) (dot c '' t)
  have hA : IsClosed A := by
    apply (closed_iff _).mpr
    intro d hd e
    have hdb : d = !b := by
      have : d ≠ b := by rintro rfl; exact hd (Or.inl rfl)
      cases d <;> cases b <;> simp_all
    subst d
    by_cases he : e = c
    · subst e
      apply small_mono _ ht
      intro i hi
      rcases hi with h | ⟨j,hj,h⟩
      · cases h
      · exact (dot_inj c h) ▸ hj
    · apply small_mono _ (small_finite _ _ finite_empty)
      intro i hi
      rcases hi with h | ⟨j,hj,h⟩
      · cases h
      · exact (he (congrArg (fun x : X => x.1) h).symm).elim
  have hi : IsCompact (K ∩ A) := hk.inter_right hA
  have hopen (x : X) (hx : x ∈ K ∩ A) : IsOpen ({x} : Set X) := by
    rcases hx.2 with h | ⟨j,_,rfl⟩
    · exact (hb (h ▸ hx.1)).elim
    · exact dot_open _ _
  obtain ⟨l,_,hl⟩ := hi.elim_nhds_subcover (fun x => {x}) (fun x hx => (hopen x hx).mem_nhds rfl)
  have hfin : (K ∩ A).Finite := l.finite_toSet.subset (by
    intro x hx
    obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp (hl hx)
    exact (show x = y from he) ▸ hy)
  apply (hfin.preimage (dot_inj c).injOn).subset
  intro p hp
  exact ⟨hp.1, Or.inr ⟨p,hp.2,rfl⟩⟩

theorem sequential_X : SequentialSpace X := by
  classical
  constructor
  intro M hM
  apply (closed_iff _).mpr
  intro b hb c
  apply polar
  intro t ht
  by_contra hinf
  let f := Set.Infinite.natEmbedding (dot c ⁻¹' M ∩ t) hinf
  let seq (n : ℕ) : Grid := f n
  have hi : Function.Injective seq := Subtype.val_injective.comp f.injective
  apply hb (hM (x := fun n => dot c (seq n)) (fun n => (f n).2.1) ?_)
  apply tendsto_nhds.mpr
  intro U hU htip
  have bad := small_inter (hU b htip c) ht
  have bad' : {n | dot c (seq n) ∉ U}.Finite :=
    (bad.preimage hi.injOn).subset (fun n hn => ⟨hn, (f n).2.2⟩)
  exact Nat.cofinite_eq_atTop ▸ (show {n | dot c (seq n) ∈ U} ∈ cofinite from bad')

abbrev G := Equiv.Perm Bool

local instance : MulAction G X where
  smul g x := (g x.1, x.2)
  one_smul _ :=  rfl
  mul_smul g h x := rfl

theorem cont_swap (g : G) : Continuous (fun x : X => g • x) := by
  apply continuous_def.mpr
  intro U hU b hb c
  have h := hU (g b) hb (g c)
  change small b c {p | dot (g c) p ∉ U}
  simpa only [small, g.injective.eq_iff] using h

theorem quotient_t2 : T2Space (Quotient (MulAction.orbitRel G X)) := by
  let proj (x : X) : OnePoint Grid := x.2
  have cp : Continuous proj := by
    apply continuous_def.mpr
    intro U hU b hb c
    exact small_finite _ _ ((OnePoint.isOpen_def.mp hU).1 hb).finite_of_discrete
  have invariant : ∀ x y : X, (MulAction.orbitRel G X).r x y → proj x = proj y := by
    rintro _ y ⟨g,rfl⟩
    rfl
  let f : Quotient (MulAction.orbitRel G X) → OnePoint Grid := Quotient.lift proj invariant
  apply T2Space.of_injective_continuous (f := f)
  · intro x y
    induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
        intro h
        change x.2 = y.2 at h
        apply Quotient.sound
        refine ⟨Equiv.swap y.1 x.1, ?_⟩
        change (Equiv.swap y.1 x.1 y.1, y.2) = (x.1, x.2)
        simp [h]
  · exact continuous_quot_lift invariant cp

theorem seq_cg {Y : Type} [TopologicalSpace Y] [SequentialSpace Y] : CompactlyGeneratedSpace Y :=
  inferInstance

theorem counter : type_of% @OMA.S_mo_255629.main := by
  intro claim
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  let _ : T2Space G := DiscreteTopology.toT2Space
  let Model := EuclideanSpace ℝ (Fin 0)
  let _ : ChartedSpace Model G := ChartedSpace.ofDiscreteTopology
  let _ : IsManifold 𝓘(ℝ, Model) ∞ G := IsManifold.of_discreteTopology ∞
  let _ : LieGroup 𝓘(ℝ, Model) ∞ G :=
    { contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  let _ : ContinuousSMul G X := ⟨continuous_prod_of_discrete_left.mpr cont_swap⟩
  let _ : CompactSpace X := compact_X
  let _ : SequentialSpace X := sequential_X
  exact ne_t2 (claim 0 G X (@seq_cg X top sequential_X) (fun K _ _ _ f hf => compact_closed (isCompact_range hf))
    quotient_t2)

end TwoLimits

theorem OMA.solution : type_of% @OMA.S_mo_255629.main := TwoLimits.counter
