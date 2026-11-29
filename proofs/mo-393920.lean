import OMAStatements.S_mo_393920

namespace OMA.S_mo_393920
open Filter Set Topology

private theorem vanish {X : Type*} [TopologicalSpace X] {V : Set C(X,ℂ)} (hv : V ∈ 𝓝 0) :
    ∃ K : Set X, IsCompact K ∧ ∀ f : C(X,ℂ), (∀ x ∈ K, f x = 0) → f ∈ V := by
  obtain ⟨S,hs,h,sub⟩ := ContinuousMap.mem_nhds_iff.mp hv
  refine ⟨⋃ p ∈ S, p.1, hs.isCompact_biUnion (fun p hp => (h _ _ hp).1), ?_⟩
  intro f hf; apply sub
  intro k u hu x hx
  rw [hf x (mem_iUnion₂.mpr ⟨(k,u),hu,hx⟩)]
  exact (h k u hu).2.2 hx

private theorem fails (Z : Type) [Group Z] [Infinite Z] [TopologicalSpace Z] [DiscreteTopology Z]
    [IsTopologicalGroup Z] : ¬ Continuous (translation (ℕ → Z)) := by
  classical
  let G := ℕ → Z
  intro tr
  have ev : Continuous (fun p : G × C(G,ℂ) => p.2 (p.1⁻¹)) := by
    simpa [Function.comp_def,translation] using (continuous_eval_const (1 : G)).comp tr
  have at0 : {p : G × C(G,ℂ) | p.2 p.1⁻¹ ≠ 1} ∈ 𝓝 ((1,0) : G × C(G,ℂ)) :=
    (isOpen_ne_fun ev continuous_const).mem_nhds (by simp)
  rw [nhds_prod_eq] at at0
  obtain ⟨U,hu,V,hv,sub⟩ := Filter.mem_prod_iff.mp at0
  obtain ⟨K,hK,small⟩ := vanish hv
  have exists_m (n : ℕ) : ∃ m : Z, m ∉ (fun x : G => x n) '' K :=
    (hK.image (continuous_apply n)).finite_of_discrete.exists_notMem
  choose m hm using exists_m
  let g (n : ℕ) : G := fun i => if i=n then (m n)⁻¹ else 1
  have lim : Tendsto g atTop (𝓝 (1 : G)) := by
    apply tendsto_pi_nhds.mpr; intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    change (1 : Z) = if i=n then (m n)⁻¹ else 1
    rw [if_neg hn.ne]
  obtain ⟨n,hn⟩ := (show ∀ᶠ n in atTop, g n ∈ U from lim hu).exists
  let f : C(G,ℂ) := ⟨fun x => if x n = m n then 1 else 0,
    (continuous_of_discreteTopology (f := fun z : Z => if z = m n then (1:ℂ) else 0)).comp (continuous_apply n)⟩
  have hf : f ∈ V := small f (fun x hx => by
    have hne : x n ≠ m n := fun eq => hm n ⟨x,hx,eq⟩
    simp [f,hne])
  have hne : f (g n)⁻¹ ≠ 1 := sub (Set.mk_mem_prod hn hf)
  apply hne
  change (if ((if n=n then (m n)⁻¹ else 1)⁻¹ : Z) = m n then (1:ℂ) else 0) = 1
  simp

end OMA.S_mo_393920

open OMA.S_mo_393920 in
theorem OMA.solution : type_of% @OMA.S_mo_393920.main := by
  constructor
  · intro hall
    let Z := Multiplicative ℤ
    letI : TopologicalSpace Z := ⊥
    letI : DiscreteTopology Z := ⟨rfl⟩
    exact fails Z (hall (ℕ → Z))
  · intro G _ _ _ _
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (G × C(G,ℂ)) × G => p.1.2 (p.1.1⁻¹ * p.2))
    exact (continuous_snd.comp continuous_fst).eval (((continuous_fst.comp continuous_fst).inv).mul continuous_snd)
