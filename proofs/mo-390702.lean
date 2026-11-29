import OMAStatements.S_mo_390702

open OMA.S_mo_390702 Filter Set Complex
open scoped Topology

private abbrev Q := {q : ℚ // 0 < q}
private abbrev A := {n : ℕ // n % 4 ≠ 3}

private def seed (n : A) : Q :=
  if n.val % 2 = 0 then ⟨(1/2:ℚ)^n.val, by positivity⟩
  else ⟨(n.val:ℚ)+2, by positivity⟩

private theorem enumExists : ∃ f : ℕ ≃ Q, ∀ n : A, f n.val = seed n := by
  classical
  have hp := (pow_right_strictAnti₀ (by norm_num : 0 < (1/2:ℚ)) (by norm_num : (1/2:ℚ)<1)).injective
  have hb (n : ℕ) : (1/2:ℚ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hs : Function.Injective seed := by
    intro x y h
    have he := congrArg Subtype.val h
    simp only [seed] at he
    split_ifs at he with hx hy hy <;> apply Subtype.ext
    · exact hp he
    · linarith [hb x.val, Nat.cast_nonneg (α := ℚ) y.val]
    · linarith [hb y.val, Nat.cast_nonneg (α := ℚ) x.val]
    · exact_mod_cast (add_right_cancel he)
  let ins (n : ℕ) : {x : ℕ // ¬ x % 4 ≠ 3} := ⟨4*n+3,by omega⟩
  have : Infinite {x : ℕ // ¬ x % 4 ≠ 3} := Infinite.of_injective ins (by
    intro a b h; have hh := congrArg Subtype.val h; dsimp [ins] at hh; omega)
  let rest (n : ℕ) : {x : Q // x ∉ range seed} :=
    ⟨⟨(1/2:ℚ)^(2*n+1), by positivity⟩, by
      rintro ⟨m,hm⟩
      have he := congrArg Subtype.val hm
      simp only [seed] at he
      split_ifs at he with h
      · have := hp he; omega
      · linarith [hb (2*n+1), Nat.cast_nonneg (α := ℚ) m.val]⟩
  have : Infinite {x : Q // x ∉ range seed} := Infinite.of_injective rest (by
    intro a b h; have he := hp (congrArg (fun z => z.val.val) h); omega)
  let rem := Classical.choice (inferInstance : Nonempty
    ({x : ℕ // ¬ x % 4 ≠ 3} ≃ {x : Q // x ∉ range seed}))
  let f := (Equiv.sumCompl (fun n : ℕ => n % 4 ≠ 3)).symm.trans
    ((Equiv.sumCongr (Equiv.ofInjective seed hs) rem).trans (Equiv.sumCompl (· ∈ range seed)))
  exact ⟨f, fun n => by simp [f]⟩

private noncomputable def v (n : ℕ) : ℝ := if n%4 = 1 ∨ n%4 = 2 then 1/(((n/4:ℕ):ℝ)+1) else 0
private noncomputable def d (n : ℕ) : ℂ := (v (n+1) : ℂ) - v n

private theorem oddZero {n : ℕ} (h : n%2 ≠ 0) : d n = 0 := by
  simp only [d, v]
  split_ifs
  · rw [show (n+1)/4 = n/4 by omega]; simp
  · omega
  · omega
  · simp

private theorem vBound (n : ℕ) : ‖v n‖ ≤ 1/(((n/4:ℕ):ℝ)+1) := by
  unfold v
  split_ifs <;> simp [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ((n/4:ℕ):ℝ)+1)] <;> positivity

private theorem dBound (n : ℕ) : ‖d n‖ ≤ 2 := by
  have h (j : ℕ) : ‖(v j : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (vBound j).trans (by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (j/4)])
  exact (norm_sub_le _ _).trans (by linarith [h (n+1),h n])

private theorem baseConverges :
    Tendsto (fun N => ∑ n ∈ Finset.range N, d n) atTop (𝓝 (0:ℂ)) := by
  have ht : Tendsto (fun n : ℕ => 1/(((n/4:ℕ):ℝ)+1)) atTop (𝓝 0) := by
    apply Tendsto.comp (g := fun n : ℕ => 1/((n:ℝ)+1)) _ (show Tendsto (fun n : ℕ => n/4) atTop atTop from
      (map_div_atTop_eq_nat 4 (by norm_num)).le)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hv : Tendsto v atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) vBound ht)
  have HH := continuous_ofReal.continuousAt.tendsto.comp hv
  have hsum (N : ℕ) : ∑ n ∈ Finset.range N, d n = (v N : ℂ) := by
    rw [show ∑ n ∈ Finset.range N, d n = (v N : ℂ) - v 0 from
      Finset.sum_range_sub (fun n => (v n : ℂ)) N]
    simp [v]
  simpa only [hsum, Function.comp_def,Complex.ofReal_zero] using HH

private noncomputable def coef (n : ℕ) : ℂ :=
  if n%4 = 1 then (1/2:ℂ)^(n+2) else d n

private theorem inDomain (f : ℕ ≃ Q) (hf : ∀ n : A, f n.val = seed n)
    {z : ℂ} (hz : z ∈ slitPlane) (hl : ‖log z‖ < 1) (hr : ‖z‖ < 2) :
    z ∈ convSet f coef := by
  let r := ‖z‖ / 2
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hs : Summable (fun n => term f coef z n - d n) := by
    apply ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left 4 |>.add
      (summable_geometric_of_lt_one hr0 hr1)).of_norm_bounded
    intro n
    change ‖term f coef z n - d n‖ ≤ 4*(1/2:ℝ)^n + r^n
    by_cases he : n%2 = 0
    · have hne : n%4 ≠ 3 := by omega
      have heq := congrArg Subtype.val (hf ⟨n,hne⟩)
      have hpow : (f n).val = (1/2:ℚ)^n := by simpa [seed,he] using heq
      have hb : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have ha : ‖log z * (1/2:ℂ)^n‖ ≤ (1/2:ℝ)^n := by
        rw [norm_mul, norm_pow]; norm_num
        nlinarith [mul_nonneg (sub_nonneg.mpr hl.le) (show 0 ≤ (1/2:ℝ)^n by positivity)]
      simp only [term,coef,if_neg (show n%4 ≠ 1 by omega),hpow,Rat.cast_pow,
        Rat.cast_div,Rat.cast_one,Rat.cast_ofNat, cpow_def_of_ne_zero (slitPlane_ne_zero hz)]
      rw [← mul_sub_one, norm_mul]
      have HH := norm_exp_sub_one_le (ha.trans hb)
      calc
        _ ≤ 2 * (2 * (1/2:ℝ)^n) := mul_le_mul (dBound _) (by linarith) (norm_nonneg _) (by norm_num)
        _ ≤ _ := by nlinarith [pow_nonneg hr0 n]
    · rw [oddZero he, sub_zero]
      by_cases hh : n%4 = 1
      · have heq := congrArg Subtype.val (hf ⟨n,by omega⟩)
        have hpow : (f n).val = ((n+2:ℕ):ℚ) := by simpa [seed,he] using heq
        simp only [term,coef,if_pos hh,hpow,Rat.cast_natCast,cpow_natCast,← mul_pow,norm_pow,norm_mul]
        have hreal : ‖(1/2 : ℂ)‖ * ‖z‖ = r := by norm_num [r]; ring
        rw [hreal]
        have H := pow_le_pow_of_le_one hr0 hr1.le (show n ≤ n+2 by omega)
        linarith [show 0 ≤ (1/2:ℝ)^n by positivity]
      · simp [term,coef,hh,oddZero he]; positivity
  refine ⟨hz, ⟨∑' n, (term f coef z n - d n), ?_⟩⟩
  have H := baseConverges.add hs.hasSum.tendsto_sum_nat
  simpa only [← Finset.sum_add_distrib,(show ∀ a b : ℂ, a+(b-a)=b from fun _ _ => by abel),zero_add] using H

private theorem absFails (f : ℕ ≃ Q) : ¬ Summable (fun n => ‖term f coef 1 n‖) := by
  intro h
  have hs := h.comp_injective (show Function.Injective (fun k : ℕ => 4*k) by
    intro a b h; change 4*a=4*b at h; omega)
  have hterm (k : ℕ) : ‖term f coef 1 (4*k)‖ = 1/((k:ℝ)+1) := by
    have h0 : (4*k)%4 = 0 := by omega
    have h1 : (4*k+1)%4 = 1 := by omega
    have hd : (4*k+1)/4 = k := by omega
    simp [term,coef,d,v,h0,h1,hd]
    simpa only [Nat.cast_add,Nat.cast_one] using Complex.norm_natCast (k+1)
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa only [Function.comp_def,hterm,Nat.cast_add,Nat.cast_one] using hs

private theorem divergesAtTwo (f : ℕ ≃ Q) (hf : ∀ n : A, f n.val = seed n) :
    (2:ℂ) ∉ convSet f coef := by
  rintro ⟨_,b,hb⟩
  have ht : Tendsto (term f coef 2) atTop (𝓝 0) := by
    have H := (hb.comp (tendsto_add_atTop_nat 1)).sub hb
    simpa [Function.comp_def,Finset.sum_range_succ] using H
  have hi : StrictMono (fun k : ℕ => 4*k+1) := fun a b h => by change 4*a+1 < 4*b+1; omega
  have hterm (k : ℕ) : term f coef 2 (4*k+1) = 1 := by
    let n := 4*k+1
    have h1 : n%4=1 := by dsimp [n]; omega
    have h2 : n%2≠0 := by dsimp [n]; omega
    have heq := congrArg Subtype.val (hf ⟨n,by omega⟩)
    have hpow : (f n).val = ((n+2:ℕ):ℚ) := by simpa [seed,h2] using heq
    change term f coef 2 n = 1
    simp only [term,coef,if_pos h1,hpow,Rat.cast_natCast,cpow_natCast,← mul_pow]
    norm_num
  have hzero := ht.comp hi.tendsto_atTop
  simp only [Function.comp_def,hterm] at hzero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hzero)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390702.main) := by
  intro hall
  obtain ⟨f,hf⟩ := enumExists
  have hnear : convSet f coef ∈ 𝓝 (1:ℂ) := by
    have hs := isOpen_slitPlane.mem_nhds one_mem_slitPlane
    have hl : ∀ᶠ z : ℂ in 𝓝 1, ‖log z‖ < 1 :=
      (continuousAt_clog one_mem_slitPlane).norm.eventually_lt continuousAt_const (by simp)
    have hr : ∀ᶠ z : ℂ in 𝓝 1, ‖z‖ < 2 :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (by norm_num)
    filter_upwards [hs,hl,hr] with z hz hzl hzr using inDomain f hf hz hzl hzr
  have h1 := mem_of_mem_nhds hnear
  have hpunct : convSet f coef ∈ 𝓝[≠] (1:ℂ) := nhdsWithin_le_nhds hnear
  have hn : ∃ z ∈ convSet f coef, z ≠ 1 := by
    have he : ∀ᶠ z : ℂ in 𝓝[≠] 1, z ∈ convSet f coef ∧ z ≠ 1 := by
      filter_upwards [hpunct, self_mem_nhdsWithin] with z hz hn using ⟨hz,hn⟩
    exact he.exists
  have hmulti := (Set.nontrivial_iff_exists_ne h1).mpr hn
  have hproper := divergesAtTwo f hf
  exact (mem_interior_iff_notMem_frontier h1).mp (mem_interior_iff_mem_nhds.mpr hnear)
    ((hall f coef hmulti).1 1 h1 (absFails f))
