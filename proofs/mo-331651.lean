import OMAStatements.S_mo_331651

open Filter Topology ENNReal

theorem OMA.two_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

theorem OMA.mem_comp {α : Type} (σ : α ≃ α) (f : lp (fun _ : α => ℂ) 2) :
    Memℓp (fun j => f (σ j)) 2 :=
  (memℓp_gen_iff OMA.two_pos).2
    (((memℓp_gen_iff OMA.two_pos).1 (lp.memℓp f)).comp_injective σ.injective)

noncomputable def OMA.perm {α : Type} (σ : α ≃ α) :
    lp (fun _ : α => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : α => ℂ) 2 where
  toFun f := ⟨fun j => f (σ.symm j), OMA.mem_comp σ.symm f⟩
  invFun f := ⟨fun j => f (σ j), OMA.mem_comp σ f⟩
  map_add' f g := rfl
  map_smul' c f := rfl
  left_inv f := by
    apply lp.ext
    funext j
    show f (σ.symm (σ j)) = f j
    rw [σ.symm_apply_apply]
  right_inv f := by
    apply lp.ext
    funext j
    show f (σ (σ.symm j)) = f j
    rw [σ.apply_symm_apply]
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow OMA.two_pos, lp.norm_eq_tsum_rpow OMA.two_pos]
    congr 1
    exact σ.symm.tsum_eq (fun j => ‖f j‖ ^ (2 : ℝ≥0∞).toReal)

theorem OMA.perm_single {α : Type} [DecidableEq α] (σ : α ≃ α) (a : α) (c : ℂ) :
    OMA.perm σ (lp.single 2 a c) = lp.single 2 (σ a) c := by
  apply lp.ext
  funext j
  show (lp.single 2 a c : lp (fun _ : α => ℂ) 2) (σ.symm j)
    = (lp.single 2 (σ a) c : lp (fun _ : α => ℂ) 2) j
  rw [lp.single_apply, lp.single_apply]
  by_cases h : j = σ a
  · subst h
    rw [σ.symm_apply_apply, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne]
    intro h'
    exact h (by rw [← h', σ.apply_symm_apply])

theorem OMA.single_dist {α : Type} [DecidableEq α] (a b : α) (h : a ≠ b) :
    1 ≤ dist (lp.single 2 a (1 : ℂ) : lp (fun _ : α => ℂ) 2) (lp.single 2 b 1) := by
  rw [dist_eq_norm]
  have h1 := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ((lp.single 2 a (1 : ℂ) : lp (fun _ : α => ℂ) 2) - lp.single 2 b 1) a
  rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply, lp.single_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne h] at h1
  simpa using h1

theorem OMA.cont {α G : Type} [DecidableEq α] [TopologicalSpace G] (Sg : G → α ≃ α)
    (hloc : ∀ g a, ∀ᶠ h in 𝓝 g, Sg h a = Sg g a) (x : lp (fun _ : α => ℂ) 2) :
    Continuous (fun g => OMA.perm (Sg g) x) := by
  rw [continuous_iff_continuousAt]
  intro g
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hs := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x
  obtain ⟨s, hs'⟩ := (hs.eventually (Metric.ball_mem_nhds x (half_pos hε))).exists
  filter_upwards [(Filter.eventually_all_finset s).2 (fun j _ => hloc g j)] with h hh
  have hv : OMA.perm (Sg h) (∑ j ∈ s, lp.single 2 j (x j))
      = OMA.perm (Sg g) (∑ j ∈ s, lp.single 2 j (x j)) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [OMA.perm_single, OMA.perm_single, hh j hj]
  calc dist (OMA.perm (Sg h) x) (OMA.perm (Sg g) x)
      ≤ dist (OMA.perm (Sg h) x) (OMA.perm (Sg h) (∑ j ∈ s, lp.single 2 j (x j)))
        + dist (OMA.perm (Sg h) (∑ j ∈ s, lp.single 2 j (x j))) (OMA.perm (Sg g) x) :=
        dist_triangle _ _ _
    _ = dist x (∑ j ∈ s, lp.single 2 j (x j)) + dist (∑ j ∈ s, lp.single 2 j (x j)) x := by
        rw [LinearIsometryEquiv.dist_map, hv, LinearIsometryEquiv.dist_map]
    _ < ε := by
        rw [dist_comm x]
        linarith

theorem OMA.topo {X I : Type} [TopologicalSpace X] [ParacompactSpace X]
    (Φ : (I → ℕ) → X) (hΦ : Continuous Φ) (D : Set (I → ℕ)) (hDc : D.Countable) (hDd : Dense D)
    (V : I → ℕ → Set X) (hVo : ∀ i n, IsOpen (V i n))
    (hV1 : ∀ g i n, Φ g ∈ V i n → g i = n)
    (hV2 : ∀ x ∈ closure (Φ '' D), ∀ i, ∃ n, x ∈ V i n)
    (hI : ∀ c : I → ℕ, ¬ Function.Injective c) : False := by
  classical
  let u : Option (I × I × ℕ) → Set X := fun a =>
    match a with
    | none => (closure (Φ '' D))ᶜ
    | some t => {x | t.1 ≠ t.2.1 ∧ x ∈ V t.1 t.2.2 ∧ x ∈ V t.2.1 t.2.2}
  have uo : ∀ a, IsOpen (u a) := by
    intro a
    cases a with
    | none => exact isClosed_closure.isOpen_compl
    | some t => exact isOpen_const.and ((hVo _ _).and (hVo _ _))
  have uc : ⋃ a, u a = Set.univ := by
    rw [Set.iUnion_eq_univ_iff]
    intro x
    by_cases hx : x ∈ closure (Φ '' D)
    · choose c hc using hV2 x hx
      have hni := hI c
      rw [Function.Injective] at hni
      push Not at hni
      obtain ⟨i, j, hij, hne⟩ := hni
      exact ⟨some (i, j, c i), hne, hc i, by rw [hij]; exact hc j⟩
    · exact ⟨none, hx⟩
  obtain ⟨v, vo, vc, vlf, vsub⟩ := precise_refinement u uo uc
  have hA : {a | ∃ d ∈ Φ '' D, d ∈ v a}.Countable := by
    refine ((hDc.image Φ).biUnion (fun d _ => (vlf.point_finite d).countable)).mono ?_
    rintro a ⟨d, hd, hda⟩
    exact Set.mem_biUnion hd hda
  have hB := hA.preimage (Option.some_injective (I × I × ℕ))
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injOn.1
    ((hB.image (fun t : I × I × ℕ => t.1)).union (hB.image (fun t : I × I × ℕ => t.2.1)))
  have hxY : Φ f ∈ closure (Φ '' D) :=
    image_closure_subset_closure_image hΦ ⟨f, by rw [hDd.closure_eq]; trivial, rfl⟩
  obtain ⟨a, ha⟩ := Set.iUnion_eq_univ_iff.1 vc (Φ f)
  have haA : ∃ d ∈ Φ '' D, d ∈ v a := by
    obtain ⟨d, hd1, hd2⟩ := mem_closure_iff.1 hxY (v a) (vo a) ha
    exact ⟨d, hd2, hd1⟩
  cases a with
  | none => exact vsub none ha hxY
  | some t =>
    obtain ⟨hne, h1, h2⟩ := vsub (some t) ha
    have e1 := hV1 f _ _ h1
    have e2 := hV1 f _ _ h2
    exact hne (hf (Or.inl ⟨t, haA, rfl⟩) (Or.inr ⟨t, haA, rfl⟩) (e1.trans e2.symm))

noncomputable def OMA.sepIdx (a b : ℕ → Bool) : ℕ :=
  @dite ℕ (a = b) (Classical.propDecidable _) (fun _ => 0)
    (fun h => Classical.choose (Function.ne_iff.1 h) + 1)

theorem OMA.sep (F : Finset (ℕ → Bool)) :
    ∃ N : ℕ, ∀ a ∈ F, ∀ b ∈ F, (∀ k : Fin N, a k = b k) → a = b := by
  classical
  refine ⟨(F ×ˢ F).sup (fun p => OMA.sepIdx p.1 p.2), ?_⟩
  intro a ha b hb hab
  by_contra hne
  have hle : OMA.sepIdx a b ≤ (F ×ˢ F).sup (fun p => OMA.sepIdx p.1 p.2) :=
    Finset.le_sup (f := fun p : (ℕ → Bool) × (ℕ → Bool) => OMA.sepIdx p.1 p.2)
      (Finset.mk_mem_product ha hb)
  rw [OMA.sepIdx, dif_neg hne] at hle
  exact Classical.choose_spec (Function.ne_iff.1 hne) (hab ⟨_, Nat.lt_of_succ_le hle⟩)

theorem OMA.dense : ∃ D : Set ((ℕ → Bool) → ℕ), D.Countable ∧ Dense D := by
  classical
  refine ⟨⋃ N : ℕ, Set.range (fun (b : (Fin N → Bool) → ℕ) (i : ℕ → Bool) => b (fun k => i k)),
    Set.countable_iUnion (fun N => Set.countable_range _), ?_⟩
  intro g
  rw [mem_closure_iff]
  intro o ho hgo
  obtain ⟨F, u, hu, hsub⟩ := isOpen_pi_iff.1 ho g hgo
  obtain ⟨N, hN⟩ := OMA.sep F
  refine ⟨fun i => if h : ∃ a ∈ F, (fun k : Fin N => a k) = (fun k : Fin N => i k)
      then g (Classical.choose h) else 0, hsub ?_, Set.mem_iUnion.2
      ⟨N, fun p => if h : ∃ a ∈ F, (fun k : Fin N => a k) = p
        then g (Classical.choose h) else 0, rfl⟩⟩
  intro a ha
  have h : ∃ a' ∈ F, (fun k : Fin N => a' k) = (fun k : Fin N => a k) :=
    ⟨a, Finset.mem_coe.1 ha, rfl⟩
  have hspec := Classical.choose_spec h
  have e : Classical.choose h = a :=
    hN _ hspec.1 a (Finset.mem_coe.1 ha) (fun k => congrFun hspec.2 k)
  show (if h : ∃ a' ∈ F, (fun k : Fin N => a' k) = (fun k : Fin N => a k)
      then g (Classical.choose h) else 0) ∈ u a
  rw [dif_pos h, e]
  exact (hu a (Finset.mem_coe.1 ha)).2

theorem OMA.aux [τ : TopologicalSpace (lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2)] [ParacompactSpace (lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2)]
    (hτ : τ = TopologicalSpace.induced (fun U : (lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2) => fun x : lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2 => U x) inferInstance) :
    False := by
  classical
  obtain ⟨D, hDc, hDd⟩ := OMA.dense
  have hdom : Continuous (fun U : (lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2) => fun x : lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2 => U x) := by
    rw [hτ]
    exact continuous_induced_dom
  have hev : ∀ x : lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2, Continuous (fun U : (lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2) => U x) := fun x =>
    (continuous_apply x).comp hdom
  have hpt : ∀ (g : (ℕ → Bool) → ℕ) (i : ℕ → Bool),
      OMA.perm (Equiv.prodShear (Equiv.refl (ℕ → Bool)) (fun i => Equiv.swap 0 (g i)))
        (lp.single 2 (i, 0) (1 : ℂ)) = lp.single 2 (i, g i) 1 := by
    intro g i
    rw [OMA.perm_single]
    simp
  refine OMA.topo
    (fun g : (ℕ → Bool) → ℕ => OMA.perm (Equiv.prodShear (Equiv.refl (ℕ → Bool)) (fun i => Equiv.swap 0 (g i))))
    ?_ D hDc hDd
    (fun i n => {U : (lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2) | dist (U (lp.single 2 (i, 0) 1)) (lp.single 2 (i, n) (1 : ℂ) : lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2) < 1 / 2})
    ?_ ?_ ?_ ?_
  · rw [hτ]
    refine continuous_induced_rng.2 (continuous_pi fun x => ?_)
    refine OMA.cont
      (fun g : (ℕ → Bool) → ℕ => Equiv.prodShear (Equiv.refl (ℕ → Bool)) (fun i => Equiv.swap 0 (g i))) ?_ x
    intro g a
    have hm : Tendsto (fun h : (ℕ → Bool) → ℕ => h a.1) (𝓝 g) (𝓝 (g a.1)) :=
      (continuous_apply a.1).tendsto g
    rw [nhds_discrete ℕ, tendsto_pure] at hm
    filter_upwards [hm] with h hh
    simp only [Equiv.prodShear_apply]
    rw [hh]
  · intro i n
    exact isOpen_lt ((hev _).dist continuous_const) continuous_const
  · intro g i n hg
    by_contra hne
    have h2 := OMA.single_dist ((i, g i) : (ℕ → Bool) × ℕ) (i, n) (by simpa using hne)
    have hg' : dist (OMA.perm (Equiv.prodShear (Equiv.refl (ℕ → Bool))
        (fun i => Equiv.swap 0 (g i))) (lp.single 2 (i, 0) (1 : ℂ)))
        (lp.single 2 (i, n) (1 : ℂ) : lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2) < 1 / 2 := hg
    rw [hpt] at hg'
    linarith
  · intro U hU i
    have hcl : IsClosed (Set.range (fun n : ℕ => (lp.single 2 (i, n) (1 : ℂ) : lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2))) := by
      refine Metric.isClosed_of_pairwise_le_dist one_pos ?_
      rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hnm
      refine OMA.single_dist _ _ (fun h => hnm ?_)
      have h' := (Prod.mk.inj h).2
      subst h'
      rfl
    have hsub : (fun g => OMA.perm (Equiv.prodShear (Equiv.refl (ℕ → Bool))
          (fun i => Equiv.swap 0 (g i)))) '' D
        ⊆ (fun U : (lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2) => U (lp.single 2 (i, 0) (1 : ℂ))) ⁻¹'
          Set.range (fun n : ℕ => (lp.single 2 (i, n) (1 : ℂ) : lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2)) := by
      rintro _ ⟨g, -, rfl⟩
      exact ⟨g i, (hpt g i).symm⟩
    obtain ⟨n, hn⟩ := closure_minimal hsub (hcl.preimage (hev _)) hU
    refine ⟨n, ?_⟩
    show dist (U (lp.single 2 (i, 0) 1)) (lp.single 2 (i, n) (1 : ℂ) : lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2) < 1 / 2
    have hn' : (lp.single 2 (i, n) (1 : ℂ) : lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2) = U (lp.single 2 (i, 0) 1) := hn
    rw [← hn', dist_self]
    norm_num
  · intro c hc
    refine Function.cantor_injective (fun s : Set ℕ => c (fun n => decide (n ∈ s))) ?_
    intro s t hst
    have h1 := hc hst
    ext n
    have h2 := congrFun h1 n
    simpa using h2

theorem OMA.solution : type_of% @OMA.S_mo_331651.main := by
  intro H0
  exact @OMA.aux
    (TopologicalSpace.induced (fun U : (lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2) => fun x : lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2 => U x) inferInstance) (H0 (lp (fun _ : (ℕ → Bool) × ℕ => ℂ) 2)) rfl
