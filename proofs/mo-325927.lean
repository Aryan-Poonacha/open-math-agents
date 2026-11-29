import OMAStatements.S_mo_325927

open AlgebraicGeometry TensorProduct OMA.S_mo_325927

theorem OMA.frac {d : ℕ} (M : Submonoid (Lat d))
    (h : Subgroup.closure (M : Set (Lat d)) = ⊤) (g : Lat d) : ∃ b ∈ M, g * b ∈ M := by
  have hg : g ∈ Subgroup.closure (M : Set (Lat d)) := h ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨1, M.one_mem, by simpa using hx⟩
  | one => exact ⟨1, M.one_mem, by simp [M.one_mem]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨b, hb, hxb⟩ := hx
    obtain ⟨c, hc, hyc⟩ := hy
    refine ⟨b * c, M.mul_mem hb hc, ?_⟩
    have := M.mul_mem hxb hyc
    rwa [mul_mul_mul_comm] at this
  | inv x _ hx =>
    obtain ⟨b, hb, hxb⟩ := hx
    exact ⟨x * b, hxb, by simpa using hb⟩

theorem OMA.denom {d : ℕ} (M : Submonoid (Lat d))
    (h : Subgroup.closure (M : Set (Lat d)) = ⊤) :
    ∃ u ∈ M, ∀ g : Lat d, ∃ N : ℕ, u ^ N * g ∈ M := by
  classical
  have : AddGroup.FG (Fin d → ℤ) := Module.Finite.iff_addGroup_fg.1 inferInstance
  obtain ⟨S, hS⟩ := (Monoid.fg_def (M := Lat d)).1 inferInstance
  choose b hb hgb using OMA.frac M h
  refine ⟨∏ s ∈ S, b s, Submonoid.prod_mem _ (fun s _ => hb s), ?_⟩
  have key : ∀ s ∈ S, (∏ t ∈ S, b t) * s ∈ M := by
    intro s hs
    rw [← Finset.mul_prod_erase S b hs]
    have h1 := M.mul_mem (hgb s) (Submonoid.prod_mem M (fun t (_ : t ∈ S.erase s) => hb t))
    rw [mul_right_comm, mul_comm (b s) s]
    exact h1
  intro g
  have hg : g ∈ Submonoid.closure (S : Set (Lat d)) := hS ▸ Submonoid.mem_top g
  induction hg using Submonoid.closure_induction with
  | mem x hx => exact ⟨1, by simpa using key x hx⟩
  | one => exact ⟨0, by simp [M.one_mem]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨K, hK⟩ := hy
    refine ⟨N + K, ?_⟩
    have := M.mul_mem hN hK
    rwa [mul_mul_mul_comm, ← pow_add] at this

theorem OMA.incl_single {d : ℕ} (M : Submonoid (Lat d)) (m : M) (c : ℂ) :
    incl M (MonoidAlgebra.single m c) = MonoidAlgebra.single (m : Lat d) c := by
  simp [incl, MonoidAlgebra.mapDomainAlgHom, MonoidAlgebra.mapDomain_single]

theorem OMA.incl_inj {d : ℕ} (M : Submonoid (Lat d)) : Function.Injective (incl M) := by
  have : Function.Injective (MonoidAlgebra.mapDomain (R := ℂ) (M.subtype : M → Lat d)) :=
    MonoidAlgebra.mapDomain_injective Subtype.val_injective
  exact this

theorem OMA.away {d : ℕ} (M : Submonoid (Lat d)) (u : Lat d) (hu : u ∈ M)
    (hN : ∀ g : Lat d, ∃ N : ℕ, u ^ N * g ∈ M) :
    @IsLocalization.Away (MonoidAlgebra ℂ M) _ (MonoidAlgebra.single ⟨u, hu⟩ 1)
      (MonoidAlgebra ℂ (Lat d)) _ (incl M).toRingHom.toAlgebra := by
  let _ : Algebra (MonoidAlgebra ℂ M) (MonoidAlgebra ℂ (Lat d)) := (incl M).toRingHom.toAlgebra
  have hmap : ∀ a : MonoidAlgebra ℂ M,
      algebraMap (MonoidAlgebra ℂ M) (MonoidAlgebra ℂ (Lat d)) a = incl M a := fun _ => rfl
  have hpow : ∀ n : ℕ, incl M ((MonoidAlgebra.single ⟨u, hu⟩ 1 : MonoidAlgebra ℂ M) ^ n)
      = MonoidAlgebra.single (u ^ n) 1 := by
    intro n
    rw [MonoidAlgebra.single_pow, OMA.incl_single]
    simp
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    rw [hmap, hpow]
    refine IsUnit.of_mul_eq_one (MonoidAlgebra.single (u ^ n)⁻¹ 1) ?_
    rw [MonoidAlgebra.single_mul_single]
    simp [MonoidAlgebra.one_def]
  · intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => exact ⟨(0, 1), by simp⟩
    | add f g hf hg =>
      obtain ⟨⟨a, ⟨s, n, rfl⟩⟩, ha⟩ := hf
      obtain ⟨⟨c, ⟨t, k, rfl⟩⟩, hc⟩ := hg
      refine ⟨(a * (MonoidAlgebra.single ⟨u, hu⟩ 1) ^ k + c * (MonoidAlgebra.single ⟨u, hu⟩ 1) ^ n,
        ⟨(MonoidAlgebra.single ⟨u, hu⟩ 1) ^ (n + k), n + k, rfl⟩), ?_⟩
      simp only [hmap] at ha hc ⊢
      rw [map_add, map_mul, map_mul, ← ha, ← hc, pow_add, map_mul]
      ring
    | single g c =>
      obtain ⟨N, hgN⟩ := hN g
      refine ⟨(MonoidAlgebra.single ⟨u ^ N * g, hgN⟩ c,
        ⟨(MonoidAlgebra.single ⟨u, hu⟩ 1) ^ N, N, rfl⟩), ?_⟩
      simp only [hmap]
      rw [hpow, OMA.incl_single, MonoidAlgebra.single_mul_single]
      simp [mul_comm]
  · intro x y hxy
    exact ⟨1, by rw [OMA.incl_inj M hxy]⟩

theorem OMA.solution : type_of% @OMA.S_mo_325927.main := by
  intro d M h
  obtain ⟨u, hu, hN⟩ := OMA.denom M h
  refine ⟨?_, ?_, ?_⟩
  · let _ : Algebra (MonoidAlgebra ℂ M) (MonoidAlgebra ℂ (Lat d)) := (incl M).toRingHom.toAlgebra
    have := OMA.away M u hu hN
    exact IsOpenImmersion.of_isLocalization (S := MonoidAlgebra ℂ (Lat d))
      (MonoidAlgebra.single (⟨u, hu⟩ : M) (1 : ℂ))
  · rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
    intro x hx
    rw [RingHom.mem_ker] at hx
    have : x = 0 := OMA.incl_inj M (by simpa using hx)
    rw [this]
    exact zero_mem _
  · refine ⟨MonoidAlgebra.lift ℂ (MonoidAlgebra ℂ (Lat d) ⊗[ℂ] MonoidAlgebra ℂ M) M
      { toFun := fun m => MonoidAlgebra.single (m : Lat d) 1 ⊗ₜ[ℂ] MonoidAlgebra.single m 1
        map_one' := by simp [MonoidAlgebra.one_def, Algebra.TensorProduct.one_def]
        map_mul' := fun a b => by
          simp [Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single] }, ?_, ?_, ?_⟩
    · refine MonoidAlgebra.algHom_ext (fun m => ?_) (Subsingleton.elim _ _)
      simp [MonoidAlgebra.lift_single, MonoidAlgebra.comul_single]
    · refine MonoidAlgebra.algHom_ext (fun m => ?_) (Subsingleton.elim _ _)
      simp [MonoidAlgebra.lift_single, MonoidAlgebra.counit_single]
    · refine MonoidAlgebra.algHom_ext (fun m => ?_) (Subsingleton.elim _ _)
      simp [MonoidAlgebra.lift_single, MonoidAlgebra.comul_single]
