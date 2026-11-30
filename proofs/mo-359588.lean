import OMAStatements.S_mo_359588

noncomputable section
open Set Filter Topology PiNat

namespace OMA.SplitCantor

abbrev X := ℕ → Bool
abbrev C (x : X) (n : ℕ) := PiNat.cylinder x n
def stops (x : X) (n : ℕ) := ∀ i, n ≤ i → x i = false
def cut (x : X) (n : ℕ) : X := fun i => if i < n then x i else false

theorem cut_stops (x : X) (n : ℕ) : stops (cut x n) n :=
  fun i hi => if_neg (by omega)
theorem cut_mem (x : X) (n : ℕ) : cut x n ∈ C x n := fun _ hi => if_pos hi
theorem stop_mono {x : X} {n m : ℕ} (h : stops x n) (hn : n ≤ m) : stops x m :=
  fun i hi => h i (hn.trans hi)
theorem eq_cut {x y : X} {n : ℕ} (h : y ∈ C x n) (hy : stops y n) : y = cut x n := by
  funext i
  by_cases hi : i < n
  · simpa [cut,hi] using h i hi
  · simp [cut,hi,hy i (by omega)]
theorem stopped_eq {x : X} {n : ℕ} (hx : stops x n) : x = cut x n :=
  eq_cut (self_mem_cylinder x n) hx

def parent (x : X) : ℕ → X
  | 0 => cut x 0
  | n+1 => if x n then cut x n else parent x n

theorem parent_stops (x : X) (n : ℕ) : stops (parent x n) n := by
  induction n with
  | zero => exact cut_stops x 0
  | succ n ih =>
    unfold parent
    split
    · exact stop_mono (cut_stops _ _) (by omega)
    · exact stop_mono ih (by omega)

theorem parent_stable {x : X} {n m : ℕ} (hx : stops x n) (hm : n ≤ m) :
    parent x m = parent x n := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih => simp [parent,hx k hk,ih]

def H (x : X) (n : ℕ) : Set X := {y | y ∈ C x n ∧ ¬stops y n}
def B (x : X) (n : ℕ) : Set X :=
  H x n ∪ {y | stops x n ∧ (y = x ∨ y ∈ H (parent x n) n)}

theorem sameH {x y : X} {n : ℕ} (h : y ∈ C x n) : H y n = H x n := by
  ext z
  simp only [H,mem_ofPred_eq,mem_cylinder_iff_eq.mp h]

theorem selfB (x : X) (n : ℕ) : x ∈ B x n := by
  by_cases hx : stops x n
  · exact Or.inr ⟨hx,Or.inl rfl⟩
  · exact Or.inl ⟨self_mem_cylinder _ _,hx⟩

theorem BofH {x y : X} {n : ℕ} (h : y ∈ H x n) : B y n = H x n := by
  rw [← sameH h.1]
  ext z
  simp [B,h.2]

theorem localB {x y : X} {n : ℕ} (h : y ∈ B x n) : B y n ⊆ B x n := by
  rcases h with h | ⟨hx,rfl|hy⟩
  · rw [BofH h]; exact fun _ hz => Or.inl hz
  · rfl
  · rw [BofH hy]; exact fun _ hz => Or.inr ⟨hx,Or.inr hz⟩

theorem Hanti (x : X) {n m : ℕ} (h : n ≤ m) : H x m ⊆ H x n :=
  fun _ hy => ⟨cylinder_anti x h hy.1, fun hs => hy.2 (stop_mono hs h)⟩

theorem Bstep (x : X) (n : ℕ) : B x (n+1) ⊆ B x n := by
  intro y hy
  rcases hy with h | ⟨hs,rfl|h⟩
  · exact Or.inl (Hanti x (by omega) h)
  · exact selfB _ n
  · cases he : x n with
    | true =>
      have hp : parent x (n+1) = cut x n := by simp [parent,he]
      rw [hp] at h
      exact Or.inl (sameH (cut_mem x n) ▸ Hanti (cut x n) (Nat.le_succ n) h)
    | false =>
      have hx : stops x n := by
        intro i hi
        rcases hi.eq_or_lt with rfl|hlt
        · exact he
        · exact hs _ hlt
      have hp : parent x (n+1) = parent x n := by simp [parent,he]
      rw [hp] at h
      exact Or.inr ⟨hx,Or.inr (Hanti _ (by omega) h)⟩

theorem Banti (x : X) {n m : ℕ} (h : n ≤ m) : B x m ⊆ B x n := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih => exact (Bstep x m).trans ih

abbrev top : TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, ∃ n, B x n ⊆ U
  isOpen_univ := fun _ _ => ⟨0,subset_univ _⟩
  isOpen_inter := by
    rintro U V hU hV x ⟨hx,hy⟩
    obtain ⟨n,hn⟩ := hU x hx
    obtain ⟨m,hm⟩ := hV x hy
    exact ⟨max n m,subset_inter ((Banti x (le_max_left _ _)).trans hn)
      ((Banti x (le_max_right _ _)).trans hm)⟩
  isOpen_sUnion := by
    rintro S hS x ⟨U,hU,hx⟩
    obtain ⟨n,hn⟩ := hS U hU x hx
    exact ⟨n,hn.trans (subset_sUnion_of_mem hU)⟩

theorem Bopen (x : X) (n : ℕ) : top.IsOpen (B x n) :=
  fun _ hy => ⟨n,localB hy⟩

theorem Hdiff (x : X) (n : ℕ) : H x n = C x n \ {cut x n} := by
  ext y
  constructor
  · rintro ⟨hy,hn⟩
    refine ⟨hy,?_⟩
    rintro (rfl : y = cut x n)
    exact hn (cut_stops _ _)
  · rintro ⟨hy,hn⟩
    exact ⟨hy,fun hs => hn (eq_cut hy hs)⟩

theorem Bstop {x : X} {n : ℕ} (hx : stops x n) : B x n = C x n ∪ H (parent x n) n := by
  ext y
  constructor
  · rintro (h|⟨_,rfl|h⟩)
    · exact Or.inl h.1
    · exact Or.inl (self_mem_cylinder _ n)
    · exact Or.inr h
  · rintro (h|h)
    · by_cases hy : stops y n
      · exact Or.inr ⟨hx,Or.inl ((eq_cut h hy).trans (stopped_eq hx).symm)⟩
      · exact Or.inl ⟨h,hy⟩
    · exact Or.inr ⟨hx,Or.inr h⟩

theorem Bnostop {x : X} {n : ℕ} (hx : ¬stops x n) : B x n = H x n := by
  ext y
  simp [B,hx]

theorem Hopen (x : X) (n : ℕ) : top.IsOpen (H x n) :=
  fun _ hy => ⟨n,(BofH hy).le⟩

theorem Hold (x : X) (n : ℕ) : IsOpen (H x n) := by
  rw [Hdiff]
  exact (isOpen_cylinder _ _ _).sdiff isClosed_singleton

theorem Bold (x : X) (n : ℕ) : IsOpen (B x n) := by
  by_cases hx : stops x n
  · rw [Bstop hx]; exact (isOpen_cylinder _ _ _).union (Hold _ _)
  · rw [Bnostop hx]; exact Hold _ _

theorem oldOpen {U : Set X} (h : top.IsOpen U) : IsOpen U := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨n,hn⟩ := h x hx
  exact mem_of_superset ((Bold x n).mem_nhds (selfB x n)) hn

theorem oldCylinder {U : Set X} {x : X} (ho : IsOpen U) (hx : x ∈ U) :
    ∃ n, C x n ⊆ U := by
  obtain ⟨_,⟨y,n,rfl⟩,hy,hn⟩ :=
    (isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hx ho
  exact ⟨n,(mem_cylinder_iff_eq.mp hy).le.trans hn⟩

def Y := X
instance : TopologicalSpace Y := top
def toY (x : X) : Y := x
def liftSet (s : Set X) : Set Y := s
theorem cid : Continuous toY := ⟨fun _ h => oldOpen h⟩
theorem image_toY (s : Set X) : toY '' s = liftSet s := Set.image_id _

def tip (x : X) (n : ℕ) := Function.update (cut x n) n true

theorem tip_mem (x : X) (n : ℕ) : tip x n ∈ H x n := by
  refine ⟨fun i hi => ?_,fun hs => ?_⟩
  · rw [tip,Function.update_of_ne (by omega : i ≠ n)]
    exact cut_mem x n i hi
  · simpa [tip] using hs n le_rfl

theorem tip_stop (x : X) (n : ℕ) : stops (tip x n) (n+1) := by
  intro i hi
  rw [tip,Function.update_of_ne (by omega : i ≠ n)]
  exact cut_stops _ _ _ (by omega)

theorem tip_parent (x : X) (n : ℕ) {m : ℕ} (hm : n+1 ≤ m) :
    parent (tip x n) m = cut x n := by
  rw [parent_stable (tip_stop x n) hm,parent]
  have ht : tip x n n = true := by simp [tip]
  simp only [ht, ↓reduceIte]
  apply (eq_cut (x := tip x n) (y := cut x n) _ (cut_stops x n)).symm
  exact fun i hi => (cut_mem x n i hi).trans (((tip_mem x n).1 i hi).symm)

noncomputable def jump (x : X) (n : ℕ) (y : X) : X := by
  classical
  exact if y = cut x n then tip x n else y

theorem jumpOpen (x : X) (n : ℕ) {U : Set X} (ho : top.IsOpen U) :
    IsOpen (jump x n ⁻¹' U) := by
  classical
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  by_cases h : y = cut x n
  · subst y
    have ht : tip x n ∈ U := by simpa [Set.mem_preimage,jump] using hy
    obtain ⟨k,hk⟩ := ho _ ht
    let m := max k (n+1)
    have hm : n+1 ≤ m := le_max_right _ _
    have hs := (Banti (tip x n) (le_max_left k (n+1))).trans hk
    refine ⟨C (cut x n) m,?_,isOpen_cylinder _ _ _,self_mem_cylinder _ _⟩
    intro z hz
    by_cases he : z = cut x n
    · simpa [Set.mem_preimage,jump,he] using ht
    · change jump x n z ∈ U
      rw [jump,if_neg he]
      apply hs
      rw [Bstop (stop_mono (tip_stop x n) hm),tip_parent x n hm]
      refine Or.inr ⟨hz,fun hstop => he ((eq_cut hz hstop).trans ?_)⟩
      exact (stopped_eq (stop_mono (cut_stops x n) (by omega : n ≤ m))).symm
  · have hU : y ∈ U := by simpa [Set.mem_preimage,jump,h] using hy
    refine ⟨U \ {cut x n},?_,(oldOpen ho).sdiff isClosed_singleton,⟨hU,h⟩⟩
    rintro z ⟨hz,hz'⟩
    change jump x n z ∈ U
    simpa [jump,show z ≠ cut x n from hz'] using hz

theorem cjump (x : X) (n : ℕ) : Continuous (toY ∘ jump x n) := ⟨fun _ ho => jumpOpen x n ho⟩

theorem Ccompact (x : X) (n : ℕ) : IsCompact (C x n) := by
  rw [C,cylinder_eq_pi]
  exact (isClosed_set_pi fun _ _ => isClosed_singleton).isCompact

theorem Hcompact (x : X) (n : ℕ) : IsCompact (liftSet (H x n)) := by
  classical
  have he : jump x n '' C x n = H x n := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      by_cases h : z = cut x n
      · simpa [jump,h] using tip_mem x n
      · rw [jump,if_neg h]
        exact ⟨hz,fun hs => h (eq_cut hz hs)⟩
    · intro h
      have hn : y ≠ cut x n := fun he => h.2 (he ▸ cut_stops x n)
      exact ⟨y,h.1,by simp [jump,hn]⟩
  have hi := (Ccompact x n).image (cjump x n)
  rwa [Set.image_comp,image_toY,he] at hi

theorem Bcompact (x : X) (n : ℕ) : IsCompact (liftSet (B x n)) := by
  by_cases hx : stops x n
  · rw [Bstop hx]
    have hc : IsCompact (liftSet (C x n)) := by
      simpa only [image_toY] using (Ccompact x n).image cid
    exact hc.union (Hcompact _ _)
  · rw [Bnostop hx]; exact Hcompact x n

theorem compact : CompactSpace Y :=
  ⟨by
    change IsCompact (liftSet (univ : Set X))
    rw [← image_toY]
    exact isCompact_univ.image cid⟩

theorem localcompact : LocallyCompactSpace Y := by
  constructor
  intro x U hU
  obtain ⟨V,hVU,hV,hx⟩ := mem_nhds_iff.mp hU
  have ho : top.IsOpen V := hV
  obtain ⟨n,hn⟩ := ho x hx
  exact ⟨liftSet (B x n),(show IsOpen (liftSet (B x n)) from Bopen x n).mem_nhds (selfB x n),hn.trans hVU,Bcompact x n⟩

theorem tOne : T1Space Y := by
  constructor
  intro y
  constructor
  change top.IsOpen {z : X | z ≠ (show X from y)}
  intro x hx
  change x ≠ y at hx
  obtain ⟨a,ha⟩ := oldCylinder (isOpen_compl_singleton : IsOpen ({y}ᶜ : Set X)) hx
  by_cases hy : ∃ n, stops y n
  · obtain ⟨n,hn⟩ := hy
    refine ⟨max a n,fun z hz hzy => ?_⟩
    subst z
    rcases hz with h|⟨_,h|h⟩
    · exact h.2 (stop_mono hn (le_max_right _ _))
    · exact hx h.symm
    · exact h.2 (stop_mono hn (le_max_right _ _))
  · by_cases hs : ∃ n, stops x n
    · obtain ⟨n,hn⟩ := hs
      have hne : parent x n ≠ y := fun he => hy ⟨n,he ▸ parent_stops x n⟩
      obtain ⟨b,hb⟩ := oldCylinder (isOpen_compl_singleton : IsOpen ({y}ᶜ : Set X)) hne
      let m := max (max a b) n
      have hmn : n ≤ m := le_max_right _ _
      refine ⟨m,?_⟩
      rw [Bstop (stop_mono hn hmn),parent_stable hn hmn]
      rintro z (h|h)
      · exact ha (cylinder_anti _ (by dsimp [m]; omega) h)
      · exact hb (cylinder_anti _ (by dsimp [m]; omega) h.1)
    · refine ⟨a,?_⟩
      rw [Bnostop (fun h => hs ⟨a,h⟩)]
      exact fun _ hz => ha hz.1

def pad (n : ℕ) (v : Fin n → Bool) : X := fun i => if h : i < n then v ⟨i,h⟩ else false
theorem pad_cut (x : X) (n : ℕ) : pad n (fun i => x i) = cut x n := by
  funext i
  by_cases hi : i < n <;> simp [pad,cut,hi]

def family : Set (Set Y) :=
  ⋃ n : ℕ, range (fun v => liftSet (H (pad n v) n)) ∪ range (fun v => liftSet (B (pad n v) n))

theorem inFamily (x : X) (n : ℕ) : liftSet (B x n) ∈ family := by
  apply mem_iUnion.mpr
  refine ⟨n,?_⟩
  by_cases hs : stops x n
  · refine Or.inr ⟨fun i => x i,?_⟩
    exact congrArg (fun z => liftSet (B z n)) ((pad_cut x n).trans (stopped_eq hs).symm)
  · refine Or.inl ⟨fun i => x i,?_⟩
    apply congrArg liftSet
    exact (congrArg (fun z => H z n) (pad_cut x n)).trans
      ((sameH (cut_mem x n)).trans (Bnostop hs).symm)

open TopologicalSpace

theorem second : SecondCountableTopology Y := by
  have hc : family.Countable := countable_iUnion fun _ =>
    (countable_range _).union (countable_range _)
  apply IsTopologicalBasis.secondCountableTopology _ hc
  apply isTopologicalBasis_of_isOpen_of_nhds
  · intro u hu
    obtain ⟨n,hn⟩ := mem_iUnion.mp hu
    rcases hn with ⟨v,rfl⟩|⟨v,rfl⟩
    · exact Hopen _ _
    · exact Bopen _ _
  · intro x U hx ho
    obtain ⟨n,hn⟩ := (show top.IsOpen U from ho) x hx
    exact ⟨liftSet (B x n),inFamily x n,selfB x n,hn⟩

theorem denseOld {s : Set Y} (hs : Dense s) : Dense (show Set X from s) := by
  apply dense_iff_inter_open.mpr
  intro U ho hne
  obtain ⟨x,hx⟩ := hne
  obtain ⟨n,hn⟩ := oldCylinder ho hx
  obtain ⟨z,hzs,hz⟩ := hs.exists_mem_open (show IsOpen (liftSet (H x n)) from Hopen x n)
    ⟨toY (tip x n),tip_mem x n⟩
  exact ⟨z,hn hz.1,hzs⟩

theorem baire : BaireSpace Y := by
  constructor
  intro u ho hd
  let v : ℕ → Set X := u
  have hv : Dense (⋂ n, v n) := dense_iInter_of_isOpen_nat
    (fun n => oldOpen (ho n)) (fun n => denseOld (hd n))
  apply dense_iff_inter_open.mpr
  intro U hU hu
  exact hv.inter_open_nonempty (show Set X from U) (oldOpen hU) hu

theorem complDense (p : X) : Dense ({p}ᶜ : Set X) := by
  apply dense_iff_inter_open.mpr
  intro U ho hne
  obtain ⟨x,hx⟩ := hne
  obtain ⟨n,hn⟩ := oldCylinder ho hx
  by_cases hp : cut x n = p
  · refine ⟨tip x n,hn (tip_mem x n).1,?_⟩
    exact fun he => (tip_mem x n).2 (he ▸ hp ▸ cut_stops x n)
  · exact ⟨cut x n,hn (cut_mem x n),hp⟩

theorem tip_value (f : Y → ℝ) (hf : Continuous f) (x : X) (n : ℕ) :
    f (tip x n) = f (cut x n) := by
  classical
  have he : f ∘ (toY ∘ jump x n) = f ∘ toY :=
    Continuous.ext_on (complDense (cut x n)) (hf.comp (cjump x n)) (hf.comp cid)
      (fun z hz => by simp [Function.comp_def,jump,show z ≠ cut x n from hz])
  change f (toY (tip x n)) = f (toY (cut x n))
  simpa [Function.comp_def,jump] using congrFun he (cut x n)

theorem cut_value (f : Y → ℝ) (hf : Continuous f) (x : X) (n : ℕ) :
    f (cut x n) = f (fun _ => false) := by
  induction n with
  | zero =>
    have e : cut x 0 = fun _ => false := by funext i; simp [cut]
    exact congrArg f e
  | succ n ih =>
    cases h : x n with
    | false =>
      have he : cut x (n+1) = cut x n := by
        funext i
        rcases lt_trichotomy i n with hi|rfl|hi
        · simp [cut,hi,show i < n+1 by omega]
        · simp [cut,h]
        · simp [cut,show ¬i < n by omega,show ¬i < n+1 by omega]
      rwa [he]
    | true =>
      have he : cut x (n+1) = tip x n := by
        funext i
        rcases lt_trichotomy i n with hi|rfl|hi
        · simp [tip,Function.update_of_ne hi.ne,cut,hi,show i < n+1 by omega]
        · simp [tip,cut,h]
        · simp [tip,Function.update_of_ne hi.ne',cut,show ¬i < n by omega,show ¬i < n+1 by omega]
      rw [he,tip_value f hf,ih]

theorem constantValue (f : Y → ℝ) (hf : Continuous f) (y : Y) :
    f y = f (fun _ => false) := by
  have hd : Dense {z : X | ∃ x n, z = cut x n} := by
    apply dense_iff_inter_open.mpr
    rintro U hU ⟨x,hx⟩
    obtain ⟨n,hn⟩ := oldCylinder hU hx
    exact ⟨cut x n,hn (cut_mem x n),x,n,rfl⟩
  have he : f ∘ toY = fun _ : X => f (fun _ => false) :=
    Continuous.ext_on hd (hf.comp cid) continuous_const
      (by rintro _ ⟨x,n,rfl⟩; exact cut_value f hf x n)
  exact congrFun he y

theorem result : type_of% @OMA.S_mo_359588.main := by
  intro h
  let : Nontrivial Y := (inferInstance : Nontrivial X)
  obtain ⟨f,hf,a,b,hab⟩ := @h Y _ compact tOne localcompact second baire _
  exact hab ((constantValue f hf a).trans (constantValue f hf b).symm)

end OMA.SplitCantor
end

theorem OMA.solution : type_of% @OMA.S_mo_359588.main := OMA.SplitCantor.result
