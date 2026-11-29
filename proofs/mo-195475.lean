import OMAStatements.S_mo_195475

open OMA.S_mo_195475 Set Filter Topology
open scoped BigOperators

namespace PlaneApprox

private abbrev P := ℝ × ℝ
private abbrev V := Fin 3 → ℤ
private abbrev T := Fin 4 → ℚ
private noncomputable def coeff (x : P) : Fin 3 → ℝ := ![x.1, x.2, Real.sqrt 2]
private noncomputable def value (x : P) (u : V) : ℝ :=
  x.1 * u 0 + x.2 * u 1 + Real.sqrt 2 * u 2
private noncomputable def err (x : P) (u : V) :=
  Metric.infDist (value x u) (range (fun i : ℤ => (i : ℝ)))
private theorem err_eq (x : P) (u : V) : approximationError (coeff x) u = err x u := by
  simp [approximationError, coeff, err, value, Fin.sum_univ_three, add_assoc]

private theorem err_cont (u : V) : Continuous (fun x : P => err x u) := by
  apply (Metric.continuous_infDist_pt _).comp
  unfold value
  fun_prop

private theorem outside_pos (a b : ℚ) (u : V) (hu : u 2 ≠ 0) :
    0 < err ((a : ℝ), (b : ℝ)) u := by
  apply (Int.isClosedEmbedding_coe_real.isClosed_range.notMem_iff_infDist_pos
    (range_nonempty _)).mp
  rintro ⟨z, hz⟩
  have hi := (irrational_sqrt_two.mul_intCast hu).ratCast_add (a * u 0 + b * u 1)
  apply hi.ne_int z
  simpa [value] using hz.symm

private def good (u : V) : Set P := {x | ∃ w : V, w ≠ 0 ∧
  lengthSq w ≤ lengthSq u ∧ err x w < err x u}

private theorem good_open (u : V) : IsOpen (good u) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨w, hw, hlen, hlt⟩
  exact ⟨_, (fun _ h => ⟨w, hw, hlen, h⟩), isOpen_lt (err_cont w) (err_cont u), hlt⟩

private def base : Set P := {x | (∃ a b : ℚ, x = ((a : ℝ), (b : ℝ))) ∧
  ∀ u : V, u 2 ≠ 0 → x ∈ good u}

private theorem base_zero : ((0, 0) : P) ∈ base := by
  refine ⟨⟨0, 0, by norm_num⟩, ?_⟩
  intro u hu
  let w : V := ![1, 0, 0]
  refine ⟨w, (fun h => by simpa [w] using congrFun h 0), ?_, ?_⟩
  · simp [lengthSq, w, Fin.sum_univ_three]
    have h := sq_pos_of_ne_zero hu
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  · have h0 : err (0, 0) w = 0 := Metric.infDist_zero_of_mem ⟨0, by simp [value, w]⟩
    rw [h0]
    simpa using outside_pos 0 0 u hu

private theorem bounded_finite (n : ℤ) : {u : V | lengthSq u < n ∧ u 2 ≠ 0}.Finite := by
  apply (finite_Icc (fun _ : Fin 3 => -n) (fun _ => n)).subset
  intro u hu
  have h (i : Fin 3) : u i ^ 2 < n := lt_of_le_of_lt
    (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)) hu.1
  constructor
  · intro i
    have h₁ := Int.le_self_sq (-u i)
    rw [neg_sq] at h₁
    linarith [h i]
  · intro i
    linarith [Int.le_self_sq (u i), h i]

private noncomputable def lin (t : T) (x : P) : ℝ :=
  t 0 + (t 1 : ℝ) * x.1 + (t 2 : ℝ) * x.2 + (t 3 : ℝ) * Real.sqrt 2

private theorem avoid_closure (t : T) (ht : t ≠ 0) :
    base ⊆ closure (base ∩ {x | lin t x ≠ 0}) := by
  rintro _ ⟨⟨a, b, rfl⟩, hab⟩
  let x : P := ((a : ℝ), (b : ℝ))
  have hx : x ∈ base := ⟨⟨a, b, rfl⟩, hab⟩
  by_cases hnz : lin t x ≠ 0
  · exact subset_closure ⟨hx, hnz⟩
  have hzero := not_ne_iff.mp hnz
  have hslope : t 1 ≠ 0 ∨ t 2 ≠ 0 := by
    by_contra! h
    have hlin : (t 0 : ℝ) + (t 3 : ℝ) * Real.sqrt 2 = 0 := by
      simpa [lin, h.1, h.2] using hzero
    have h3 : t 3 = 0 := by
      by_contra hn
      exact ((irrational_sqrt_two.ratCast_mul hn).ratCast_add (t 0)).ne_int 0 (by simpa using hlin)
    have h0 : t 0 = 0 := by simpa [h3] using hlin
    apply ht
    funext i
    fin_cases i <;> simp [h.1, h.2, h0, h3]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, t 1 + t 2 * k ≠ 0 := by
    by_cases h : t 1 = 0
    · exact ⟨1, by simpa [h] using hslope.resolve_left (not_ne_iff.mpr h)⟩
    · exact ⟨0, by simpa using h⟩
  let path (s : ℚ) : P := (((a + s : ℚ) : ℝ), ((b + k * s : ℚ) : ℝ))
  have hpath : Continuous path := by unfold path; fun_prop
  have hp0 : path 0 = x := by simp [path, x]
  let c : ℚ := b - k * a
  let q : ℤ := c.den
  let w : V := ![-k * q, q, 0]
  have hq : q ≠ 0 := by dsimp [q]; exact_mod_cast c.den_nz
  have hw : w ≠ 0 := fun h => hq (by simpa [w] using congrFun h 1)
  have hwzero (s : ℚ) : err (path s) w = 0 := by
    apply Metric.infDist_zero_of_mem
    refine ⟨c.num, ?_⟩
    have hden : (c.num : ℚ) = c * c.den := (div_eq_iff (by exact_mod_cast c.den_nz)).mp c.num_div_den
    push_cast
    simp only [value, path, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      q]
    push_cast
    have H := congrArg (fun z : ℚ => (z : ℝ)) hden
    push_cast at H
    rw [H]
    simp [c]
    ring
  rw [mem_closure_iff]
  intro O hO hxO
  let L := 𝓝[≠] (0 : ℚ)
  have hlim : Tendsto path L (𝓝 x) := by
    rw [← hp0]
    exact hpath.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hshort : ∀ᶠ s in L, ∀ u ∈ {u : V | lengthSq u < lengthSq w ∧ u 2 ≠ 0}, path s ∈ good u := by
    apply (bounded_finite _).eventually_all.mpr
    intro u hu
    exact hlim ((good_open u).mem_nhds (hab u hu.2))
  have hne : ∀ᶠ s in L, s ≠ 0 := self_mem_nhdsWithin
  have hnear : ∀ᶠ s in L, path s ∈ O := hlim (hO.mem_nhds hxO)
  obtain ⟨s, hsO, hs, hsne⟩ := (hnear.and (hshort.and hne)).exists
  refine ⟨path s, hsO, ⟨⟨a+s, b+k*s, rfl⟩, ?_⟩, ?_⟩
  · intro u hu
    by_cases h : lengthSq u < lengthSq w
    · exact hs u ⟨h, hu⟩
    · exact ⟨w, hw, le_of_not_gt h, (hwzero s).symm ▸ outside_pos _ _ u hu⟩
  · have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hsne
    have hk' : (t 1 : ℝ) + (t 2 : ℝ) * k ≠ 0 := by exact_mod_cast hk
    have hd : lin t (path s) = lin t x + ((t 1 : ℝ) + (t 2 : ℝ) * k) * s := by
      simp [lin, path, x]
      ring
    change lin t (path s) ≠ 0
    rw [hd, hzero, zero_add]
    exact mul_ne_zero hk' hs'

private theorem dense_on (S : Set P) (h : base ⊆ closure (base ∩ S)) :
    Dense {x : closure base | x.val ∈ S} := by
  intro x
  apply closure_subtype.mpr
  apply closure_minimal (s := base) _ isClosed_closure x.property
  intro y hy
  apply closure_mono _ (h hy)
  rintro z ⟨hb, hz⟩
  exact ⟨⟨z, subset_closure hb⟩, hz, rfl⟩

private abbrev Index := {u : V // u 2 ≠ 0} ⊕ {t : T // t ≠ 0}

private def condition : Index → Set P :=
  Sum.elim (fun u => good u.val) (fun t => {x | lin t.val x ≠ 0})

private theorem existence : ∃ x : P, (∀ u : V, u 2 ≠ 0 → x ∈ good u) ∧
    ∀ t : T, t ≠ 0 → lin t x ≠ 0 := by
  let X := ↥(closure base)
  have : CompleteSpace X := isClosed_closure.completeSpace_coe
  have : Nonempty X := ⟨⟨(0,0), subset_closure base_zero⟩⟩
  let U (i : Index) := {x : X | x.val ∈ condition i}
  have ho (i : Index) : IsOpen (U i) := by
    apply Continuous.isOpen_preimage continuous_subtype_val
    cases i with
    | inl u => exact good_open _
    | inr t =>
      change IsOpen {x : P | lin t.val x ≠ 0}
      apply IsOpen.preimage _ isOpen_ne
      unfold lin
      fun_prop
  have hd (i : Index) : Dense (U i) := by
    apply dense_on
    cases i with
    | inl u => exact fun _ hx => subset_closure ⟨hx, hx.2 _ u.property⟩
    | inr t => exact avoid_closure _ t.property
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  have hall := mem_iInter.mp hx
  exact ⟨x.val, fun u hu => hall (.inl ⟨u, hu⟩), fun t ht => hall (.inr ⟨t, ht⟩)⟩

end PlaneApprox

open PlaneApprox

theorem OMA.solution : type_of% @OMA.S_mo_195475.main := by
  obtain ⟨x, hgood, hlin⟩ := existence
  refine ⟨2, coeff x, ?_, ?_⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro t h i
    by_contra hi
    have ht : t ≠ 0 := fun he => hi (congrFun he i)
    apply hlin t ht
    simpa [lin, coeff, Fin.sum_univ_succ, Rat.smul_def, smul_eq_mul, add_assoc] using h
  · intro u hu
    by_contra hn
    obtain ⟨w, hw, hl, he⟩ := hgood u hn
    exact (not_lt_of_ge (hu.2 w hw hl)) (by simpa only [err_eq] using he)

