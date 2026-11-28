import OMAReductions.R_Erdos787_erdos_787_variants_sanders_R1
import Mathlib.Algebra.Module.Submodule.Union

/-!
Choi (1971) transferred this sum-avoidance problem from reals to integers.
The rational linear functional used in the equality proof of Ian Qvist
(@Genbox, PR #76) only needs to separate pairs here: preserving true sums
suffices to pull a sum-avoiding subset back.
-/

lemma OMA.integerModel (A : Finset ℝ) :
    ∃ f : ℝ → ℤ, Set.InjOn f (A : Set ℝ) ∧
      ∀ a ∈ A, ∀ b ∈ A, a + b ∈ A → f (a + b) = f a + f b := by
  classical
  obtain ⟨L, hL⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ)
    (fun p : A.offDiag => p.val.1 - p.val.2)
    (fun p => sub_ne_zero.mpr (Finset.mem_offDiag.mp p.property).2.2)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) A L
  have scaled (a : ℝ) (ha : a ∈ A) : ∃ z : ℤ, (z : ℚ) = (d.val : ℚ) * L a := by
    simpa [IsLocalization.IsInteger, Algebra.smul_def] using hd a ha
  choose! f hf using scaled
  have hd0 : (d.val : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero d
  refine ⟨f, ?_, ?_⟩
  · intro a ha b hb hab
    by_contra hne
    have hsep := hL ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩⟩
    have h := congrArg (fun z : ℤ => (z : ℚ)) hab
    rw [hf a ha, hf b hb] at h
    exact hsep (by simp [map_sub, mul_left_cancel₀ hd0 h])
  · intro a ha b hb hab
    apply Rat.intCast_injective
    rw [Int.cast_add, hf a ha, hf b hb, hf _ hab, map_add, mul_add]

theorem OMA.solution : OMA.R_Erdos787_erdos_787_variants_sanders_R1.H1 := by
  classical
  intro n
  apply csSup_le
  · exact ⟨0, fun A _ => ⟨∅, Finset.empty_subset _, Nat.zero_le _, by
      simp [Finset.restrictedSumset]⟩⟩
  · intro m hm
    apply Erdos787.le_g
    intro A hA
    obtain ⟨f, hfinj, hadd⟩ := OMA.integerModel A
    obtain ⟨C, hC, hmC, hfree⟩ := hm (A.image f) ((Finset.card_image_of_injOn hfinj).trans hA)
    let B := A.filter (fun a => f a ∈ C)
    have hBC : C ⊆ B.image f := by
      intro c hc
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hC hc)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hc⟩, rfl⟩
    refine ⟨B, Finset.filter_subset _ _, hmC.trans ((Finset.card_le_card hBC).trans Finset.card_image_le), ?_⟩
    apply (Erdos787.disjoint_restrictedSumset_iff _ _).mpr
    intro a ha b hb hne hab
    obtain ⟨haA, haC⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbA, hbC⟩ := Finset.mem_filter.mp hb
    apply (Erdos787.disjoint_restrictedSumset_iff _ _).mp hfree _ haC _ hbC
      (fun h => hne (hfinj haA hbA h))
    exact Finset.mem_image.mpr ⟨a + b, hab, hadd a haA b hbA hab⟩
