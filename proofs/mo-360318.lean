import OMAStatements.S_mo_360318

open Filter
open scoped Topology

private theorem normalization {d D k : ℝ} (hd : 0 < d) (hD : 0 < D) (hk : 0 ≤ k) (hk' : k ≤ 1) :
    let d' := k*d+(1-k)*D
    min d D ≤ min d' D ∧ d'/min d' D ≤ d/min d D := by
  dsimp only
  by_cases h : d ≤ D
  · have h1 : d ≤ k*d+(1-k)*D := by nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr h)]
    have h2 : k*d+(1-k)*D ≤ D := by nlinarith [mul_nonneg hk (sub_nonneg.mpr h)]
    rw [min_eq_left h, min_eq_left h2, div_self hd.ne', div_self (hd.trans_le h1).ne']
    exact ⟨h1,le_rfl⟩
  · have h1 : D ≤ k*d+(1-k)*D := by nlinarith [mul_nonneg hk (sub_nonneg.mpr (le_of_not_ge h))]
    have h2 : k*d+(1-k)*D ≤ d := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr (le_of_not_ge h))]
    rw [min_eq_right (le_of_not_ge h), min_eq_right h1]
    exact ⟨le_rfl, div_le_div_of_nonneg_right h2 hD.le⟩

private theorem energy_step {P X a d e w v k : ℝ}
    (hP : 0 ≤ P) (hX : 0 ≤ X) (hk : 0 ≤ k) (ha : 0 < a) (hw : 0 < w)
    (hv : w ≤ v) (hde : e/v ≤ d/w) :
    (P+k*X+e/a)/v ≤ (P+X+d/a)/w - (1-k)*X/w := by
  calc
    _ = (P+k*X)/v+(e/v)/a := by ring
    _ ≤ (P+k*X)/w+(d/w)/a :=
      add_le_add (div_le_div_of_nonneg_left (by positivity) hw hv)
        (div_le_div_of_nonneg_right hde ha.le)
    _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_360318.main := by
  intro α β L a b hα hα' hβ hβ' hL h₀ hab ha₀ ha hb
  let r := (1+α-β)/(1+α)
  let k := α^2
  let D := L/(1-k)
  have hk : 0 < k := by dsimp [k]; positivity
  have hk' : k < 1 := by dsimp [k]; nlinarith [mul_pos (sub_pos.mpr hα') (show 0 < 1+α by linarith)]
  have hD : 0 < D := div_pos hL (sub_pos.mpr hk')
  have hLD : (1-k)*D = L := by dsimp [D]; field_simp [(sub_pos.mpr hk').ne']
  have hα1 : 0 < 1+α := by linarith
  have hr : 0 < r := div_pos (by linarith) hα1
  have hr' : r < 1 := (div_lt_one hα1).mpr (by linarith)
  have hr2 : 0 < 1-r^2 := by nlinarith [mul_pos (sub_pos.mpr hr') (show 0 < 1+r by linarith)]
  have hcr : (1+α)*r = 1+α-β := by unfold r; field_simp
  let A (n : ℕ) := a (n+1)
  let B (n : ℕ) := b (n+1)
  let d (n : ℕ) := A n * a n - (B n)^2
  have hnext (n : ℕ) (hn : 0 < A n) : d (n+1) = k*d n+L := by
    dsimp [d,A,B,k]
    rw [ha n,hb (n+1)]
    change 0 < a (n+1) at hn
    field_simp
    ring
  have hinit : 0 < A 0 ∧ 0 < d 0 := by
    have hB : B 0 = (1-β)*a 0 := by
      dsimp [B]; rw [hb 0, ← hab]; ring
    have hA : A 0 = a 0 := ha₀.symm
    constructor
    · rwa [hA]
    · dsimp only [d]; rw [hB,hA]
      nlinarith [mul_pos (mul_pos hβ (show 0 < 2-β by linarith)) (sq_pos_of_pos h₀)]
  have hpos (n : ℕ) : 0 < A n ∧ 0 < d n := by
    induction n with
    | zero => exact hinit
    | succ n ih =>
      have h₁ := ih.1
      have h₂ : 0 < d (n+1) := by rw [hnext n h₁]; exact add_pos (mul_pos hk ih.2) hL
      refine ⟨?_,h₂⟩
      have he : 0 < A (n+1)*A n := by
        change 0 < A (n+1)*A n-B (n+1)^2 at h₂
        linarith [sq_nonneg (B (n+1))]
      exact pos_of_mul_pos_left he h₁.le
  have hrec (n : ℕ) : d (n+1) = k*d n + (1-k)*D := by rw [hnext n (hpos n).1,hLD]
  have hexp (n : ℕ) : d n = D+k^n*(d 0-D) := by
    induction n with
    | zero => ring
    | succ n ih => rw [hrec, ih, pow_succ]; ring
  have dlim : Tendsto d atTop (𝓝 D) := by
    simpa only [← hexp, zero_mul, add_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hk.le hk').mul_const (d 0-D) |>.const_add D
  let e (n : ℕ) := B n-r*A n
  let X (n : ℕ) := (e n)^2/A n
  let P (n : ℕ) := (1-r^2)*A n
  let H (n : ℕ) := A n+a n-2*r*B n
  let w (n : ℕ) := min (d n) D
  let E (n : ℕ) := H n / w n
  have hw (n : ℕ) : 0 < w n := lt_min (hpos n).2 hD
  have hP (n : ℕ) : 0 ≤ P n := mul_nonneg hr2.le (hpos n).1.le
  have hX (n : ℕ) : 0 ≤ X n := div_nonneg (sq_nonneg _) (hpos n).1.le
  have hB (n : ℕ) : B (n+1) = r*A n-α*e n := by
    change b ((n+1)+1) = _
    rw [hb, ← hcr]
    dsimp [e,A,B]
    ring
  have hH (n : ℕ) : H n = P n+X n+d n/A n := by
    have hNZ := (hpos n).1.ne'
    dsimp only [H,P,X,e,d]
    field_simp
    ring
  have hHs (n : ℕ) : H (n+1) = P n+k*X n+d (n+1)/A n := by
    have hNZ := (hpos n).1.ne'
    change A (n+1)+A n-2*r*B (n+1) =
      (1-r^2)*A n + k*(e n^2/A n) + (A (n+1)*A n-B (n+1)^2)/A n
    rw [hB]
    dsimp only [k]
    field_simp
    ring
  have hEstep (n : ℕ) : E (n+1) ≤ E n - (1-k)*X n/w n := by
    have hh := normalization (hpos n).2 hD hk.le hk'.le
    dsimp only at hh
    rw [← hrec n] at hh
    dsimp only [E]; rw [hHs, hH]
    exact energy_step (hP n) (hX n) hk.le (hpos n).1 (hw n) hh.1 hh.2
  have hE : Antitone E := antitone_nat_of_succ_le fun n => (hEstep n).trans
    (sub_le_self _ (div_nonneg (mul_nonneg (sub_nonneg.mpr hk'.le) (hX n)) (hw n).le))
  have hEb : BddBelow (Set.range E) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    apply div_nonneg _ (hw n).le
    rw [hH]
    exact add_nonneg (add_nonneg (hP n) (hX n)) (div_nonneg (hpos n).2.le (hpos n).1.le)
  let el := ⨅ n, E n
  have elim' : Tendsto E atTop (𝓝 el) := tendsto_atTop_ciInf hE hEb
  have wlim : Tendsto w atTop (𝓝 D) := by simpa only [min_self] using dlim.min (tendsto_const_nhds (x := D))
  have Hlim : Tendsto H atTop (𝓝 (el*D)) := by
    convert! elim'.mul wlim using 1
    funext n
    exact (div_mul_cancel₀ (H n) (hw n).ne').symm
  have Xlim : Tendsto X atTop (𝓝 0) := by
    apply squeeze_zero (fun n => hX n) (g := fun n => (E n-E (n+1))*w n/(1-k))
    · intro n
      apply (le_div_iff₀ (sub_pos.mpr hk')).mpr
      have h := (div_le_iff₀ (hw n)).mp (show (1-k)*X n/w n ≤ E n-E (n+1) by linarith [hEstep n])
      linarith
    · simpa using (((elim'.sub (elim'.comp (tendsto_add_atTop_nat 1))).mul wlim).div_const (1-k))
  have elim0 : Tendsto e atTop (𝓝 0) := by
    have hs : Tendsto (fun n => (e n)^2) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => sq_nonneg _) (g := fun n => H n*X n/(1-r^2))
      · intro n
        have hAH : P n ≤ H n := by rw [hH]; linarith [hX n, div_nonneg (hpos n).2.le (hpos n).1.le]
        have heX : A n*X n = e n^2 := by dsimp only [X]; field_simp [(hpos n).1.ne']
        apply (le_div_iff₀ hr2).mpr
        change (1-r^2)*A n ≤ H n at hAH
        nlinarith only [mul_le_mul_of_nonneg_right hAH (hX n), heX]
      · simpa using (Hlim.mul Xlim).div_const (1-r^2)
    apply (tendsto_zero_iff_abs_tendsto_zero e).mpr
    change Tendsto (fun n => |e n|) atTop (𝓝 0)
    simpa [Real.sqrt_sq_eq_abs] using hs.sqrt

  let c := 2*r*(1-r^2)
  have hc : 0 < c := mul_pos (mul_pos (by norm_num) hr) hr2
  let M := r*(el*D)/c
  have Aeq (n : ℕ) : A n = (r*H (n+1)+e (n+1)+(1-2*r^2)*α*e n)/c := by
    apply (eq_div_iff hc.ne').mpr
    change A n*(2*r*(1-r^2)) = r*(A (n+1)+A n-2*r*B (n+1))+
      (B (n+1)-r*A (n+1))+(1-2*r^2)*α*e n
    rw [hB]
    ring
  have Alim : Tendsto A atTop (𝓝 M) := by
    have hlim := ((((Hlim.comp (tendsto_add_atTop_nat 1)).const_mul r).add
      (elim0.comp (tendsto_add_atTop_nat 1))).add (elim0.const_mul ((1-2*r^2)*α))).div_const c
    simpa only [Function.comp_apply, mul_zero, add_zero, ← Aeq, M] using hlim
  have Blim : Tendsto B atTop (𝓝 (r*M)) := by
    have he (n : ℕ) : r*A n+e n = B n := by dsimp only [e]; ring
    simpa only [he,add_zero] using (Alim.const_mul r).add elim0
  have heq : D = M*M-(r*M)^2 := by
    apply tendsto_nhds_unique (dlim.comp (tendsto_add_atTop_nat 1))
    exact ((Alim.comp (tendsto_add_atTop_nat 1)).mul Alim).sub
      ((Blim.comp (tendsto_add_atTop_nat 1)).pow 2)
  have hM : 0 ≤ M := ge_of_tendsto' Alim fun n => (hpos n).1.le
  have hroot : Real.sqrt (L/((1-k)*(1-r^2))) = M := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) hM]
    apply (div_eq_iff (mul_ne_zero (sub_ne_zero.mpr hk'.ne') hr2.ne')).mpr
    rw [← hLD, heq]
    ring
  change Tendsto (fun n => (A n,B n)) atTop (𝓝
    (Real.sqrt (L/((1-k)*(1-r^2))),r*Real.sqrt (L/((1-k)*(1-r^2)))))
  rw [hroot]
  exact Alim.prodMk_nhds Blim
