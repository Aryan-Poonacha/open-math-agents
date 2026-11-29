import OMAStatements.S_mo_266737

open OMA.S_mo_266737 Ordinal Set
open scoped Ordinal

namespace UpperExample

lemma dense_interval {S : Set ℝ} (h : Dense S) :
    Dense (((↑) : Icc (0:ℝ) 1 → ℝ) ⁻¹' S) := by
  intro x
  apply closure_subtype.mpr
  have hs : Ioo (0:ℝ) 1 ⊆ closure (((↑) : Icc (0:ℝ) 1 → ℝ) '' (((↑) : Icc (0:ℝ) 1 → ℝ) ⁻¹' S)) := by
    apply (h.open_subset_closure_inter isOpen_Ioo).trans
    apply closure_mono
    rintro z ⟨hz,hS⟩
    exact ⟨⟨z,hz.1.le,hz.2.le⟩,hS,rfl⟩
  have hh := closure_minimal hs isClosed_closure
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at hh
  exact hh x.property

lemma regular {E : Type} [TopologicalSpace E] {v : E → ℝ} {c : ℝ} {S : Set E}
    (hS : Dense S) (h : ∀ x, v x ≤ c) (heq : ∀ x ∈ S, v x = c) :
    IsReg v (fun _ => c) := by
  refine ⟨⟨upperSemicontinuous_const,h⟩,?_⟩
  intro g hg x
  have hsub : S ⊆ g ⁻¹' Ici c := by
    intro z hz
    exact (heq z hz) ▸ hg.2 z
  exact closure_minimal hsub (hg.1.isClosed_preimage c) (hS x)

end UpperExample

theorem OMA.solution : type_of% @OMA.S_mo_266737.main := by
  classical
  let E := Icc (0:ℝ) 1
  let S : Set E := ((↑) : E → ℝ) ⁻¹' Set.range ((↑) : ℚ → ℝ)
  have hS : Dense S := UpperExample.dense_interval Rat.denseRange_cast
  have hT : Dense Sᶜ := UpperExample.dense_interval dense_irrational
  have hone (x : E) (hx : x ∈ S) : rationalIndicator x = 1 := if_pos hx
  have hzero (x : E) (hx : x ∈ Sᶜ) : rationalIndicator x = 0 := if_neg hx
  have hb (x : E) : 0 ≤ rationalIndicator x ∧ rationalIndicator x ≤ 1 := by
    by_cases hs : x ∈ S
    · rw [hone x hs]; norm_num
    · rw [hzero x hs]; norm_num
  refine ⟨hb,?_⟩
  rintro ⟨a,hfirst,hsucc,hlim⟩
  have hstage (n : ℕ) : a ((n+1 : ℕ) : Ordinal) = fun _ => (n+1 : ℝ) := by
    induction n with
    | zero =>
      simpa using (hfirst one_lt_omega0.le).unique
        (UpperExample.regular hS (fun x => (hb x).2) hone)
    | succ n ih =>
      let i : Ordinal.{0} := ((n+1 : ℕ) : Ordinal)
      have hi : 0 < i := by dsimp [i]; positivity
      have hik : i+1 ≤ ω := by simpa only [i, ← Nat.cast_succ] using (natCast_lt_omega0 (n+2)).le
      obtain ⟨b,hr,ha⟩ := hsucc i hi hik
      have hi' : a i = fun _ => (n+1 : ℝ) := ih
      rw [hi'] at hr
      have hb' : b = fun _ => (n+1 : ℝ) := hr.unique
        (UpperExample.regular hT (fun x => by linarith [(hb x).1])
          (fun x hx => by
            change (n : ℝ) + 1 - rationalIndicator x = (n : ℝ) + 1
            linarith [hzero x hx]))
      rw [hb'] at ha
      have hh := ha.unique (UpperExample.regular hS
        (c := (n+1 : ℝ)+1) (fun x => by linarith [(hb x).2])
        (fun x hx => by rw [hone x hx]))
      simpa only [i, Nat.cast_succ, Nat.cast_add, Nat.cast_one] using hh
  let z : E := ⟨0,le_rfl,zero_le_one⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (a ω z)
  have hin := (hlim ω isSuccLimit_omega0 le_rfl).1.2 ((n+1 : ℕ) : Ordinal)
    (by positivity) (natCast_lt_omega0 _) z
  rw [hstage] at hin
  linarith
