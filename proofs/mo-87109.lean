import OMAStatements.S_mo_87109

open MeasureTheory Filter Set

theorem wPow {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : Equiv.Perm X)
    (hpres : MeasurePreserving (fun x : X => T x) μ μ)
    (hinv : Measurable (fun x : X => T.symm x)) (m : ℤ) :
    MeasurePreserving (fun x : X => (T ^ m) x) μ μ := by
  have hsymm : MeasurePreserving (fun x : X => T.symm x) μ μ :=
    MeasurePreserving.symm (⟨T, hpres.measurable, hinv⟩ : X ≃ᵐ X) hpres
  cases m with
  | ofNat k =>
    have h := hpres.iterate k
    have e : (fun x : X => (T ^ (Int.ofNat k)) x) = (fun x : X => T x)^[k] := by
      funext x
      rw [Int.ofNat_eq_natCast, zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
    rw [e]; exact h
  | negSucc k =>
    have h := hsymm.iterate (k + 1)
    have e : (fun x : X => (T ^ (Int.negSucc k)) x) = (fun x : X => T.symm x)^[k + 1] := by
      funext x
      rw [zpow_negSucc, ← inv_pow, ← Equiv.Perm.iterate_eq_pow]
      rfl
    rw [e]; exact h

theorem OMA.solution : type_of% @OMA.S_mo_87109.main := by
  intro X _ μ _ T hpres hinv _ _ n W hW hdisj _ A hA hfinite
  have hmp := wPow μ T hpres hinv
  have hmeasC : ∀ i, MeasurableSet ((T ^ (n i)) '' W) := by
    intro i
    have e : (T ^ (n i)) '' W = (fun x : X => (T ^ (-(n i))) x) ⁻¹' W := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        show (T ^ (-(n i))) ((T ^ (n i)) w) ∈ W
        rw [← Equiv.Perm.mul_apply, ← zpow_add]
        simpa using hw
      · intro hx
        refine ⟨(T ^ (-(n i))) x, hx, ?_⟩
        rw [← Equiv.Perm.mul_apply, ← zpow_add]
        simp
    rw [e]
    exact (hmp _).measurable hW
  have key : ∀ k : ℕ, ∀ᵐ x ∂μ, ∀ᶠ i in atTop,
      x ∉ {x | x ∈ (T ^ (n k)) '' W ∧ (T ^ (n i - n k)) x ∈ A} := by
    intro k
    apply ae_eventually_notMem
    have hle : ∀ i, μ {x | x ∈ (T ^ (n k)) '' W ∧ (T ^ (n i - n k)) x ∈ A} ≤
        μ ((T ^ (n i)) '' W ∩ A) := by
      intro i
      have hpre := (hmp (n i - n k)).measure_preimage ((hmeasC i).inter hA).nullMeasurableSet
      rw [← hpre]
      apply measure_mono
      rintro x ⟨⟨w, hw, rfl⟩, hxA⟩
      show (T ^ (n i - n k)) ((T ^ (n k)) w) ∈ (T ^ (n i)) '' W ∩ A
      refine ⟨⟨w, hw, ?_⟩, hxA⟩
      rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
    have hsum : ∑' i, μ ((T ^ (n i)) '' W ∩ A) ≤ μ A := by
      rw [← measure_iUnion
        (fun i j hij => (hdisj i j hij).mono inter_subset_left inter_subset_left)
        (fun i => (hmeasC i).inter hA)]
      exact measure_mono (iUnion_subset fun i => inter_subset_right)
    exact ne_of_lt (lt_of_le_of_lt ((ENNReal.tsum_le_tsum hle).trans hsum) hfinite)
  have hall := ae_all_iff.mpr key
  filter_upwards [hall] with x hx hxA k hxk
  have hev := hx k
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine (Set.finite_lt_nat N).subset ?_
  intro i hi
  by_contra hlt
  exact hN i (not_lt.mp hlt) ⟨hxk, hi.2⟩
