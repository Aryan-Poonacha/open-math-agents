import OMAStatements.S_mo_261315

open Module

private theorem moveGenerator {n : ℕ} {S : Type} [AddCommGroup S] [Module ℂ S]
    (E : Fin n → Module.End ℂ S)
    (ha : ∀ i j, i ≠ j → E i * E j = -(E j * E i)) (i : Fin n) (l : List (Fin n)) :
    E i * (l.map E).prod =
      (-1 : ℂ)^(l.length - l.count i) • ((l.map E).prod * E i) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    by_cases hij : j = i
    · subst j
      simpa [mul_assoc, mul_smul_comm] using congrArg (fun a => E i * a) ih
    · have hc : l.length + 1 - l.count i = (l.length - l.count i) + 1 := by
        have := List.count_le_length (a := i) (l := l)
        omega
      simp only [List.map_cons, List.prod_cons, List.length_cons, List.count_cons_of_ne hij, hc]
      rw [← mul_assoc, ha i j (Ne.symm hij), neg_mul, mul_assoc, ih]
      simp [pow_succ, mul_smul_comm, mul_assoc]

private theorem traceZero {S : Type} [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
    {e g : Module.End ℂ S} (he : e * e = 1) (h : e * g = -(g * e)) :
    LinearMap.trace ℂ S g = 0 := by
  have hx : LinearMap.trace ℂ S (-g) = LinearMap.trace ℂ S g := calc
    _ = LinearMap.trace ℂ S (e * (g * e)) := by rw [← mul_assoc, h, neg_mul, mul_assoc, he, mul_one]
    _ = LinearMap.trace ℂ S ((g * e) * e) := LinearMap.trace_mul_comm _ _ _
    _ = _ := by rw [mul_assoc, he, mul_one]
  rw [map_neg] at hx
  linear_combination -hx / 2

theorem OMA.solution : type_of% @OMA.S_mo_261315.main := by
  intro n S _ _ _ _ E he ha hirr l hl r
  let g := Complex.I ^ r • (l.map E).prod
  change g^2 = 1 → _
  intro hg
  by_cases hnil : l = []
  · subst l
    simp [LinearMap.trace_one]
  simp only [if_neg hnil]
  have hmove (i : Fin n) :
      E i * g = (-1 : ℂ)^(l.length - l.count i) • (g * E i) := by
    simp only [g, mul_smul_comm, smul_mul_assoc, moveGenerator E ha i l]
    exact smul_comm _ _ _
  by_cases hzero : (∃ i, i ∉ l) ∨ Even l.length
  · rw [if_pos hzero]
    obtain ⟨i, hi⟩ : ∃ i, Odd (l.length - l.count i) := by
      by_cases hv : Even l.length
      · obtain ⟨i,hm⟩ := List.exists_mem_of_ne_nil l hnil
        refine ⟨i, ?_⟩
        rw [List.count_eq_one_of_mem hl hm, Nat.odd_iff]
        have := Nat.even_iff.mp hv
        have := List.length_pos_iff.mpr hnil
        omega
      · obtain ⟨i,hm⟩ := hzero.resolve_right hv
        exact ⟨i, by simpa [hl.count, hm] using Nat.not_even_iff_odd.mp hv⟩
    change LinearMap.trace ℂ S g = 0
    exact traceZero (g := g) (he i) (by simpa [hi.neg_one_pow] using hmove i)
  · rw [if_neg hzero]
    have hm (i : Fin n) : i ∈ l := by by_contra hi; exact hzero (.inl ⟨i,hi⟩)
    have hodd : ¬ Even l.length := fun h => hzero (.inr h)
    have hcomm (i : Fin n) : E i * g = g * E i := by
      have hpar : Even (l.length - l.count i) := by
        rw [List.count_eq_one_of_mem hl (hm i), Nat.even_iff]
        have := Nat.not_even_iff.mp hodd
        omega
      simpa [hpar.neg_one_pow] using hmove i
    let U := g.eigenspace (1 : ℂ)
    have hmem (x : S) : x ∈ U ↔ g x = x := by simp [U]
    have hinv (i : Fin n) (x : S) (hx : x ∈ U) : E i x ∈ U := by
      apply (hmem _).mpr
      have h := LinearMap.congr_fun (hcomm i).symm x
      simpa [Module.End.mul_apply, (hmem _).mp hx] using h
    rcases hirr U hinv with hbot | htop
    · right
      have hgg (x : S) : g (g x) = x := LinearMap.congr_fun (by simpa [pow_two] using hg : g*g = 1) x
      have hneg : g = -1 := by
        ext x
        have hx := (hmem (g x + x)).mpr (by rw [map_add, hgg, add_comm])
        rw [hbot, Submodule.mem_bot] at hx
        exact eq_neg_of_add_eq_zero_left hx
      change LinearMap.trace ℂ S g = _
      simp [hneg, LinearMap.trace_one]
    · left
      have hone : g = 1 := by
        ext x
        exact (hmem x).mp (htop ▸ Submodule.mem_top)
      change LinearMap.trace ℂ S g = _
      simp [hone, LinearMap.trace_one]
