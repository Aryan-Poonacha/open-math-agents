import OMAStatements.S_mo_432958

namespace SineKernel
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

def z (s t : ℝ) := exp s * cosh t
def b (s t : ℝ) := exp s * sinh t
def K (s t : ℝ) := exp (-z s t)
def moment (p : ℝ → ℝ → ℝ) (s : ℝ) := ∫ t in Ioi (0:ℝ), p s t * K s t
def Bound (p : ℝ → ℝ → ℝ) := ∀ s t, |p s t| ≤ (1+z s t)^2

theorem zp (s t : ℝ) : 0 < z s t := mul_pos (exp_pos _) (cosh_pos _)
theorem kp (s t : ℝ) : 0 < K s t := exp_pos _
theorem absb (s t : ℝ) : |b s t| ≤ z s t := by
  rw [b,abs_mul,abs_of_pos (exp_pos s),z]
  apply mul_le_mul_of_nonneg_left _ (exp_pos s).le
  rw [abs_le]
  constructor
  · have := Real.sinh_lt_cosh (x := -t)
    simp only [sinh_neg,cosh_neg] at this
    linarith
  · exact (Real.sinh_lt_cosh (x := t)).le

theorem decay (s t : ℝ) : (1+z s t)^2 * K s t ≤ 54*exp (-s)*exp (-t) := by
  let v := z s t
  have hv : 0 ≤ v := (zp ..).le
  have h1 := Real.add_one_le_exp (v/3)
  have h3 := pow_le_pow_left₀ (show 0 ≤ v/3+1 by linarith) h1 3
  have he : exp (v/3)^3 = exp v := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [he] at h3
  have hp : v*(1+v)^2 ≤ 27*exp v := by nlinarith [sq_nonneg v]
  have hlow : exp (s+t)/2 ≤ v := by
    dsimp [v,z]
    rw [Real.exp_add,Real.cosh_eq]
    nlinarith [mul_pos (exp_pos s) (exp_pos (-t))]
  have hh := mul_le_mul_of_nonneg_right hlow (sq_nonneg (1+v))
  change (1+v)^2 * exp (-v) ≤ _
  rw [exp_neg,inv_eq_one_div, ← div_eq_mul_one_div,div_le_iff₀ (exp_pos _)]
  have hz := mul_le_mul_of_nonneg_left (show exp (s+t)*(1+v)^2 ≤ 54*exp v by linarith)
    (exp_pos (-(s+t))).le
  rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul] at hz
  calc
    _ ≤ _ := hz
    _ = _ := by rw [neg_add, exp_add]; ring

theorem envelope {p : ℝ → ℝ → ℝ} (h : Bound p) (s t : ℝ) :
    |p s t*K s t| ≤ 54*exp (-s)*exp (-t) := by
  rw [abs_mul,abs_of_pos (kp ..)]
  exact (mul_le_mul_of_nonneg_right (h s t) (kp ..).le).trans (decay ..)

theorem intg {p : ℝ → ℝ → ℝ} (h : Bound p) (s : ℝ) (hc : Continuous (p s)) :
    IntegrableOn (fun t => p s t*K s t) (Ioi (0:ℝ)) := by
  apply ((integrableOn_exp_neg_Ioi 0).const_mul (54*exp (-s))).mono'
    ((hc.mul (by unfold K z; fun_prop)).aestronglyMeasurable)
  exact .of_forall (envelope h s)

theorem moment_le {p : ℝ → ℝ → ℝ} (h : Bound p) (s : ℝ) :
    |moment p s| ≤ 54*exp (-s) := by
  calc
    _ ≤ ∫ t in Ioi (0:ℝ), |p s t*K s t| := by
      simpa only [moment,Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0:ℝ))) (fun t => p s t*K s t))
    _ ≤ ∫ t in Ioi (0:ℝ), (54*exp (-s))*exp (-t) :=
      integral_mono_of_nonneg (by filter_upwards with t; exact abs_nonneg _)
        ((integrableOn_exp_neg_Ioi 0).const_mul _) (.of_forall (envelope h s))
    _ = _ := by rw [integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]

theorem moment_zero {p} (h : Bound p) : Tendsto (moment p) atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun s => moment_le h s)
  simpa using (tendsto_const_nhds (x := (54:ℝ))).mul tendsto_exp_neg_atTop_nhds_zero

theorem limit_t {p} (h : Bound p) (s : ℝ) :
    Tendsto (fun t => p s t*K s t) atTop (𝓝 0) := by
  apply squeeze_zero_norm (envelope h s)
  simpa using (tendsto_const_nhds (x := 54*exp (-s))).mul tendsto_exp_neg_atTop_nhds_zero

theorem diff_moment {p q : ℝ → ℝ → ℝ} (hp : Bound p) (hq : Bound q)
    (cp : ∀ s, Continuous (p s)) (cq : ∀ s, Continuous (q s))
    (hd : ∀ s t, HasDerivAt (fun a => p a t*K a t) (q s t*K s t) s) (s : ℝ) :
    HasDerivAt (moment p) (moment q s) s := by
  let F := fun a t => p a t*K a t
  let F' := fun a t => q a t*K a t
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (μ := volume.restrict (Ioi (0:ℝ))) (s := Ioi (s-1)) (bound := fun t => 54*exp (-(s-1))*exp (-t))
    (Ioi_mem_nhds (by linarith)) ?_ (intg hp s (cp s)) ?_ ?_ ?_ ?_).2
  · exact .of_forall fun a => ((cp a).mul (by unfold K z; fun_prop)).aestronglyMeasurable
  · exact ((cq s).mul (by unfold K z; fun_prop)).aestronglyMeasurable
  · refine .of_forall fun t a (ha : s-1<a) => (envelope hq a t).trans ?_
    gcongr
  · exact (integrableOn_exp_neg_Ioi 0).const_mul _
  · exact .of_forall fun t a _ => hd a t

def S (x t : ℝ) := sin (x*t)
def Cc (x t : ℝ) := cos (x*t)
def pU (x : ℝ) (_s t : ℝ) := tanh t*S x t
def pV (x : ℝ) (_s t : ℝ) := Cc x t
def pW (x s t : ℝ) := z s t * Cc x t
def pB (x s t : ℝ) := -b s t*S x t
def pZ (x s t : ℝ) := (z s t - (z s t)^2)*Cc x t
def pT (x s t : ℝ) := ((b s t)^2-z s t)*Cc x t
def U (x : ℝ) := moment (pU x)
def V (x s : ℝ) := -x * moment (pV x) s
def W (x s : ℝ) := x * moment (pW x) s

theorem btrig {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} (hp : Bound p) (hf : ∀ t, |f t| ≤ 1) :
    Bound (fun s t => p s t*f t) := by
  intro s t
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf t)).trans (hp s t)
theorem boundsU (x : ℝ) : Bound (pU x) := by
  apply btrig _ (fun t => Real.abs_sin_le_one (x*t))
  intro s t
  exact (abs_tanh_lt_one t).le.trans (by nlinarith [zp s t,sq_nonneg (z s t)])
theorem boundsV (x : ℝ) : Bound (pV x) := fun s t =>
  (abs_cos_le_one (x*t)).trans (by nlinarith [zp s t,sq_nonneg (z s t)])
theorem boundsW (x : ℝ) : Bound (pW x) := by
  apply btrig _ (fun t => abs_cos_le_one (x*t))
  intro s t
  rw [abs_of_pos (zp s t)]
  nlinarith [zp s t,sq_nonneg (z s t)]
theorem boundsB (x : ℝ) : Bound (pB x) := by
  apply btrig _ (fun t => abs_sin_le_one (x*t))
  intro s t
  rw [abs_neg]
  nlinarith [absb s t,zp s t,sq_nonneg (z s t)]
theorem boundsZ (x : ℝ) : Bound (pZ x) := by
  apply btrig _ (fun t => abs_cos_le_one (x*t))
  intro s t
  rw [abs_le]; constructor <;> nlinarith [zp s t,sq_nonneg (z s t)]
theorem boundsT (x : ℝ) : Bound (pT x) := by
  apply btrig _ (fun t => abs_cos_le_one (x*t))
  intro s t
  have h := sq_le_sq' (abs_le.mp (absb s t)).1 (abs_le.mp (absb s t)).2
  rw [abs_le]; constructor <;> nlinarith [zp s t,sq_nonneg (z s t),sq_nonneg (b s t)]

theorem dzs (s t : ℝ) : HasDerivAt (fun a => z a t) (z s t) s :=
  (hasDerivAt_exp s).mul_const _
theorem dKs (s t : ℝ) : HasDerivAt (fun a => K a t) (-z s t*K s t) s := by
  apply ((dzs s t).neg.exp).congr_deriv; simp [K,mul_comm]
theorem dbt (s t : ℝ) : HasDerivAt (b s) (z s t) t :=
  (hasDerivAt_sinh t).const_mul _
theorem dKt (s t : ℝ) : HasDerivAt (K s) (-b s t*K s t) t := by
  have h : HasDerivAt (z s) (b s t) t := (hasDerivAt_cosh t).const_mul _
  apply h.neg.exp.congr_deriv; simp [K,mul_comm]
theorem dS (x t : ℝ) : HasDerivAt (S x) (x*Cc x t) t := by
  apply ((hasDerivAt_id t).const_mul x).sin.congr_deriv; simp [Cc,mul_comm]
theorem dC (x t : ℝ) : HasDerivAt (Cc x) (-x*S x t) t := by
  apply ((hasDerivAt_id t).const_mul x).cos.congr_deriv; simp [S,mul_comm]
theorem tz (s t : ℝ) : tanh t*z s t = b s t := by
  simp only [tanh_eq_sinh_div_cosh,z,b]
  field_simp [(cosh_pos t).ne']
theorem zb (s t : ℝ) : z s t ^ 2 - b s t ^ 2 = exp s ^ 2 := by
  simp only [z,b,mul_pow,← mul_sub,cosh_sq_sub_sinh_sq,mul_one]

theorem cU (x a : ℝ) : Continuous (pU x a) := by
  unfold pU S
  simp_rw [tanh_eq_sinh_div_cosh]
  exact (continuous_sinh.div continuous_cosh (fun t => (cosh_pos t).ne')).mul (by fun_prop)

theorem dU (x s : ℝ) : HasDerivAt (U x) (V x s) s := by
  have h := diff_moment (boundsU x) (boundsB x)
    (cU x) (fun a => by unfold pB b S; fun_prop)
    (fun a t => by
      apply ((dKs a t).const_mul (pU x a t)).congr_deriv
      dsimp [pU,pB]; rw [← tz a t]; ring) s
  have iB := intg (boundsB x) s (by unfold pB b S; fun_prop)
  have iV := intg (boundsV x) s (by unfold pV Cc; fun_prop)
  have hsin : Bound (fun _ t => S x t) := fun a t =>
    (abs_sin_le_one _).trans (by nlinarith [zp a t,sq_nonneg (z a t)])
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ))
    (f := fun t => S x t*K s t)
    (f' := fun t => pB x s t*K s t + x*(pV x s t*K s t))
    (fun t _ => by apply ((dS x t).mul (dKt s t)).congr_deriv; dsimp [pB,pV]; ring)
    (iB.add (iV.const_mul x)) (limit_t hsin s)
  rw [integral_add iB (iV.const_mul x),integral_const_mul] at hi
  change moment (pB x) s + x * moment (pV x) s = _ at hi
  simp [S] at hi
  apply h.congr_deriv
  unfold V
  linarith

theorem dV (x s : ℝ) : HasDerivAt (V x) (W x s) s := by
  have h := diff_moment (boundsV x)
    (q := fun a t => -(pW x a t))
    (fun a t => by simpa only [abs_neg] using boundsW x a t)
    (fun a => by unfold pV Cc; fun_prop) (fun a => by unfold pW z Cc; fun_prop)
    (fun a t => by
      apply ((dKs a t).const_mul (pV x a t)).congr_deriv
      dsimp [pV,pW]; ring) s
  apply (h.const_mul (-x)).congr_deriv
  simp only [W,moment,neg_mul,integral_neg,mul_neg,neg_neg]

theorem dW (x s : ℝ) : HasDerivAt (W x) ((exp s ^ 2-x^2)*V x s) s := by
  have h := diff_moment (boundsW x) (boundsZ x)
    (fun a => by unfold pW z Cc; fun_prop) (fun a => by unfold pZ z Cc; fun_prop)
    (fun a t => by
      apply (((dzs a t).mul_const (Cc x t)).mul (dKs a t)).congr_deriv
      dsimp [pZ]; ring) s
  have iT := intg (boundsT x) s (by unfold pT b z Cc; fun_prop)
  have iV := intg (boundsV x) s (by unfold pV Cc; fun_prop)
  have hcos : Bound (fun a t => -b a t*Cc x t) := by
    apply btrig _ (fun t => abs_cos_le_one (x*t))
    intro a t; rw [abs_neg]
    nlinarith [absb a t,zp a t,sq_nonneg (z a t)]
  have hsin : Bound (fun _ t => S x t) := fun a t =>
    (abs_sin_le_one _).trans (by nlinarith [zp a t,sq_nonneg (z a t)])
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ))
    (f := fun t => (-b s t*Cc x t)*K s t + x*(S x t*K s t))
    (f' := fun t => pT x s t*K s t + x^2*(pV x s t*K s t))
    (fun t _ => by
      apply ((((dbt s t).neg.mul (dC x t)).mul (dKt s t)).add
        (((dS x t).mul (dKt s t)).const_mul x)).congr_deriv
      dsimp [pT,pV]; ring)
    (iT.add (iV.const_mul _))
    (by simpa using (limit_t hcos s).add ((limit_t hsin s).const_mul x))
  rw [integral_add iT (iV.const_mul _),integral_const_mul] at hi
  change moment (pT x) s + x^2*moment (pV x) s = _ at hi
  simp [b,S] at hi
  have hz : moment (pZ x) s = -(exp s^2 * moment (pV x) s + moment (pT x) s) := by
    simp only [moment,← integral_const_mul,← integral_add (iV.const_mul _) iT,← integral_neg]
    apply integral_congr_ae
    exact .of_forall fun t => by dsimp [pZ,pT,pV]; rw [← zb s t]; ring
  apply (h.const_mul x).congr_deriv
  rw [hz]; unfold V; nlinarith [congrArg (fun y : ℝ => x*y) hi]

def E (x s : ℝ) := V x s ^ 2 - 2*U x s*W x s + (exp s*U x s)^2 - x^2*U x s^2
theorem dE (x s : ℝ) : HasDerivAt (E x) (2*exp s ^ 2*U x s ^ 2) s := by
  apply (((((dV x s).pow 2).sub (((dU x s).const_mul 2).mul (dW x s))).add
    (((hasDerivAt_exp s).mul (dU x s)).pow 2)).sub (((dU x s).pow 2).const_mul (x^2))).congr_deriv
  dsimp only [Pi.mul_apply,Pi.pow_apply]
  ring
theorem smallU (x s t : ℝ) : |pU x s t| ≤ 1 := by
  rw [pU,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (abs_tanh_lt_one t).le
theorem limE (x : ℝ) : Tendsto (E x) atTop (𝓝 0) := by
  have u := moment_zero (boundsU x)
  have v := (moment_zero (boundsV x)).const_mul (-x)
  have w := (moment_zero (boundsW x)).const_mul x
  have e : Tendsto (fun s => exp s*U x s) atTop (𝓝 0) := by
    have h : Bound (fun s t => exp s*pU x s t) := by
      intro s t
      rw [abs_mul,abs_of_pos (exp_pos _)]
      have hz : exp s ≤ z s t := by unfold z; exact le_mul_of_one_le_right (exp_pos _).le (one_le_cosh _)
      exact (mul_le_of_le_one_right (exp_pos _).le (smallU x s t)).trans
        (by nlinarith [hz,zp s t,sq_nonneg (z s t)])
    apply (moment_zero h).congr
    intro s; unfold U moment; simp only [mul_assoc,integral_const_mul]
  change Tendsto (U x) atTop (𝓝 0) at u
  change Tendsto (V x) atTop (𝓝 (-x*0)) at v
  change Tendsto (W x) atTop (𝓝 (x*0)) at w
  unfold E
  simpa only [mul_zero,zero_pow (by decide : 2 ≠ 0),zero_sub,neg_zero,add_zero,sub_zero] using ((((v.pow 2).sub ((u.const_mul 2).mul w)).add (e.pow 2)).sub ((u.pow 2).const_mul (x^2)))
theorem monoE (x : ℝ) : Monotone (E x) := by
  apply monotone_of_deriv_nonneg (fun s => (dE x s).differentiableAt)
  intro s; rw [(dE x s).deriv]; positivity
theorem ray (x a : ℝ) (ha : U x a = 0) : ∀ s, a < s → U x s = 0 := by
  have hn (s : ℝ) : E x s ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds (limE x)
    ((eventually_ge_atTop s).mono fun _ ht => monoE x ht)
  have he (s : ℝ) (h : a ≤ s) : E x s = 0 := by
    apply le_antisymm (hn s)
    calc
      0 ≤ E x a := by simp [E,ha,sq_nonneg]
      _ ≤ _ := monoE x h
  intro s hs
  have hc : HasDerivAt (E x) 0 s :=
    (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq (by filter_upwards [Ioi_mem_nhds hs] with t ht using he t (le_of_lt ht))
  have hd := (dE x s).unique hc
  rcases mul_eq_zero.mp hd with h|h
  · have := mul_pos (by norm_num : (0:ℝ)<2) (sq_pos_of_pos (exp_pos s)); linarith
  · exact sq_eq_zero_iff.mp h

theorem eventually_pos (x : ℝ) (hx : 0 < x) : ∀ᶠ s in atTop, 0 < U x s := by
  let h := π/(2*x)
  have hh : 0 < h := div_pos pi_pos (by positivity)
  have hh2 : h < 2*h := by linarith
  have hh0 : 0 ≤ 2*h := by linarith
  have hpi : x*(2*h) = π := by dsimp [h]; field_simp
  let f := pU x 0
  let A := ∫ t in (0:ℝ)..h, f t
  have fc : Continuous f := cU x 0
  have fpos (t : ℝ) (ht : 0<t) (ht' : t<2*h) : 0 < f t := by
    apply mul_pos
    · rw [tanh_eq_sinh_div_cosh]; exact div_pos (sinh_pos_iff.mpr ht) (cosh_pos _)
    · exact sin_pos_of_pos_of_lt_pi (mul_pos hx ht) (hpi ▸ mul_lt_mul_of_pos_left ht' hx)
  have fn (t : ℝ) (ht : 0≤t) (ht' : t≤2*h) : 0 ≤ f t := by
    apply mul_nonneg
    · rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_nonneg_iff.mpr ht) (cosh_pos _).le
    · exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hx.le ht) (hpi ▸ mul_le_mul_of_nonneg_left ht' hx.le)
  have ap : 0 < A := intervalIntegral.intervalIntegral_pos_of_pos_on (fc.intervalIntegrable ..)
    (fun t ht => fpos t ht.1 (ht.2.trans hh2)) hh
  let B := ∫ t in Ioi (2*h), K 0 t
  have i0 : IntegrableOn (K 0) (Ioi (0:ℝ)) := by
    have hb : Bound (fun _ _ => (1:ℝ)) := fun s t => by
      rw [abs_one]; nlinarith [zp s t,sq_nonneg (z s t)]
    simpa only [one_mul] using intg hb 0 continuous_const
  have ib := i0.mono_set (Ioi_subset_Ioi hh0)
  let D := cosh (2*h)-cosh h
  have dp : 0 < D := sub_pos.mpr (cosh_strictMonoOn hh.le hh0 hh2)
  have small : Tendsto (fun s => (B*exp (cosh (2*h))) * exp (-(D*exp s))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_exp_atTop.const_mul_atTop dp)).const_mul (B*exp (cosh (2*h)))
  filter_upwards [small.eventually_lt_const ap,eventually_ge_atTop (0:ℝ)] with s hs hs0
  let r := exp s
  have hr : 1 ≤ r := (one_le_exp_iff).mpr hs0
  let L := exp (-(r-1)*cosh (2*h))
  have hfactor : L*B < K s h*A := by
    have eqn : K s h*((B*exp (cosh (2*h)))*exp (-(D*exp s))) = L*B := by
      dsimp [L,K,z,D,r]
      rw [show exp (-(exp s*cosh h))*((B*exp (cosh (2*h)))*exp (-((cosh (2*h)-cosh h)*exp s))) =
        B*(exp (-(exp s*cosh h))*exp (cosh (2*h))*exp (-((cosh (2*h)-cosh h)*exp s))) by ring]
      rw [← exp_add,← exp_add,mul_comm B]
      congr 2; ring
    rw [← eqn]
    exact mul_lt_mul_of_pos_left hs (kp ..)
  let g := fun t => f t*K s t
  have gc : Continuous g := fc.mul (by unfold K z; fun_prop)
  have gi : IntegrableOn g (Ioi (0:ℝ)) := intg (boundsU x) s (cU x s)
  have gh := gi.mono_set (Ioi_subset_Ioi hh.le)
  have g2 := gi.mono_set (Ioi_subset_Ioi hh0)
  have first : K s h*A ≤ ∫ t in (0:ℝ)..h, g t := by
    dsimp only [A]; rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hh.le ((continuous_const.mul fc).intervalIntegrable ..) (gc.intervalIntegrable ..)
    intro t ht
    dsimp [g]; rw [mul_comm (K s h)]
    apply mul_le_mul_of_nonneg_left _ (fn t ht.1 (ht.2.trans hh2.le))
    unfold K z
    apply exp_le_exp.mpr; exact neg_le_neg (mul_le_mul_of_nonneg_left
      (cosh_strictMonoOn.monotoneOn ht.1 hh.le ht.2) (exp_pos _).le)
  have middle : 0 ≤ ∫ t in h..2*h, g t := intervalIntegral.integral_nonneg hh2.le
    (fun t ht => mul_nonneg (fn t (hh.le.trans ht.1) ht.2) (kp ..).le)
  have tail : -(L*B) ≤ ∫ t in Ioi (2*h), g t := by
    dsimp only [B]; rw [← neg_mul,← integral_const_mul]
    apply setIntegral_mono_on (ib.const_mul _) g2 measurableSet_Ioi
    intro t ht
    have lower : -1 ≤ f t := (abs_le.mp (smallU x 0 t)).1
    have ke : K s t ≤ L*K 0 t := by
      dsimp [K,z,L,r]; rw [exp_zero,one_mul,← exp_add,exp_le_exp]
      have ch := cosh_strictMonoOn.monotoneOn hh0 (hh0.trans ht.le) ht.le
      have := mul_le_mul_of_nonneg_left ch (sub_nonneg.mpr hr)
      dsimp [r] at this; linarith
    change -L*K 0 t ≤ f t*K s t
    calc
      _ ≤ (-1)*K s t := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right lower (kp ..).le
  have split1 := intervalIntegral.integral_interval_add_Ioi gi gh
  have split2 := intervalIntegral.integral_interval_add_Ioi gh g2
  change 0 < ∫ t in Ioi (0:ℝ), g t
  linarith
theorem pos (x : ℝ) (hx : 0<x) : 0<U x 0 := by
  have hne (a : ℝ) : U x a ≠ 0 := by
    intro ha
    obtain ⟨s,hs,hp⟩ := ((eventually_gt_atTop a).and (eventually_pos x hx)).exists
    exact hp.ne' (ray x a ha s hs)
  by_contra! hn
  obtain ⟨s,hs,hp⟩ := ((eventually_ge_atTop (0:ℝ)).and (eventually_pos x hx)).exists
  have hc : Continuous (U x) := continuous_iff_continuousAt.mpr fun a => (dU x a).continuousAt
  obtain ⟨a,_,ha⟩ := intermediate_value_Icc hs hc.continuousOn (show (0:ℝ) ∈ Icc (U x 0) (U x s) from ⟨hn,hp.le⟩)
  exact hne a ha
end
end SineKernel

theorem OMA.solution : type_of% @OMA.S_mo_432958.main := by
  intro x hx
  simpa [SineKernel.U,SineKernel.moment,SineKernel.pU,SineKernel.S,SineKernel.K,SineKernel.z,mul_right_comm] using SineKernel.pos x hx
