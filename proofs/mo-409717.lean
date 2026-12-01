import OMAStatements.S_mo_409717

namespace OMA.S_mo_409717

open Filter Set
open scoped Topology

private abbrev Plane := Fin 2 → ℂ
private abbrev Poly := MvPolynomial (Fin 2) ℂ
private noncomputable abbrev h : Poly := MvPolynomial.X 0

private lemma restrict_poly (b : Poly) :
    ∃ p : Polynomial ℂ, ∀ y : ℂ, p.eval y = MvPolynomial.eval ![0,y] b := by
  induction b using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c, by simp⟩
  | add a b ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p+q, by simp [hp,hq]⟩
  | mul_X a i ha =>
    obtain ⟨p,hp⟩ := ha
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨p * Polynomial.X, by simp [hp]⟩

private lemma slice {P : Plane → Prop} (hg : generalOn h P) (a : ℂ) :
    ∃ y : ℂ, Complex.sin y = Complex.sin a ∧ P ![0,y] := by
  obtain ⟨b, ⟨x,hx,hb⟩, hall⟩ := hg
  obtain ⟨p,hp⟩ := restrict_poly b
  have hx₀ : x 0 = 0 := by simpa using hx
  have he : ![0,x 1] = x := by ext i; fin_cases i <;> simp [hx₀]
  have hn : p ≠ 0 := by
    intro h₀
    exact hb (by rw [← he, ← hp, h₀]; simp)
  let seq (n : ℕ) : ℂ := a + n * (2 * (Real.pi : ℂ))
  have hinj : Function.Injective seq := by
    intro n m eqn
    have hπ : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have eq' := (mul_left_inj' hπ).mp (add_left_cancel eqn)
    exact_mod_cast eq'
  have hit : ∃ n : ℕ, p.eval (seq n) ≠ 0 := by
    by_contra! hallzero
    apply hn
    apply p.eq_zero_of_infinite_isRoot
    exact (infinite_range_of_injective hinj).mono (by rintro _ ⟨n,rfl⟩; exact hallzero n)
  obtain ⟨n,hn⟩ := hit
  exact ⟨seq n, Complex.sin_add_nat_mul_two_pi a n,
    hall _ (by simp) (by change MvPolynomial.eval ![0,seq n] b ≠ 0; rwa [← hp])⟩

private noncomputable def exampleFun (x : Plane) : ℂ :=
  Complex.sin (x 1) * Complex.exp (x 0)⁻¹

private lemma regular : AnalyticOnNhd ℂ exampleFun (offZero h) := by
  intro x hx
  have hx₀ : x 0 ≠ 0 := by simpa [offZero] using hx
  change AnalyticAt ℂ (fun z : Plane => Complex.sin (z 1) * Complex.exp (z 0)⁻¹) x
  have proj (i : Fin 2) : AnalyticAt ℂ (fun z : Plane => z i) x :=
    (ContinuousLinearMap.proj i : Plane →L[ℂ] ℂ).analyticAt _
  exact (Complex.analyticAt_sin.comp (proj 1)).mul ((proj 0).fun_inv hx₀).cexp'

private lemma no_extension (k : ℕ) (y : ℂ) (hy : Complex.sin y = 1) :
    ¬ extendsNear h h exampleFun k ![0,y] := by
  rintro ⟨G,hG,he⟩
  let path (u : ℝ) : Plane := ![((u:ℂ)⁻¹), y]
  have hp : Tendsto path atTop (𝓝 ![0,y]) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · simpa [path, ← Complex.ofReal_inv, Function.comp_def] using
        (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    · exact tendsto_const_nhds
  have hp' : Tendsto path atTop (𝓝[offZero h] ![0,y]) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hp, ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    simpa [offZero,path] using hu.ne'
  have hlim := (hG.continuousAt.tendsto.comp hp).norm
  have heq : (fun u : ℝ => Real.exp u / u^k) =ᶠ[atTop] (fun u => ‖G (path u)‖) := by
    filter_upwards [hp'.eventually he, eventually_gt_atTop (0:ℝ)] with u hu hu₀
    rw [← hu]
    simp [path, exampleFun, hy, ← Complex.ofReal_exp, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu₀, abs_of_pos (Real.exp_pos _), div_eq_mul_inv,
      mul_comm]
  exact not_tendsto_atTop_of_tendsto_nhds (hlim.congr' heq.symm) (Real.tendsto_exp_div_pow_atTop k)

end OMA.S_mo_409717

open OMA.S_mo_409717

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409717.main) := by
  intro H
  have hf : ¬ ∃ k : ℕ, generalOn h (extendsNear h h exampleFun k) := by
    rintro ⟨k,hk⟩
    obtain ⟨y,hy,ext⟩ := slice hk ((Real.pi : ℂ)/2)
    exact no_extension k y (hy.trans Complex.sin_pi_div_two) ext
  have hg := H 2 (by decide) h h (MvPolynomial.X_ne_zero 0)
    MvPolynomial.X_prime.irreducible dvd_rfl exampleFun regular hf
  obtain ⟨y,hy,hall⟩ := slice hg 0
  rw [Complex.sin_zero] at hy
  let v : Plane := ![1,0]
  have hv : v ≠ 0 := fun e => by simpa [v] using congrFun e 0
  apply hall v hv ⟨1, by simp [offZero,v]⟩
  have he : (fun t : ℂ => exampleFun (![0,y] + t • v)) = fun _ => 0 := by
    funext t
    simp [exampleFun, v, hy]
  rw [he]
  exact MeromorphicAt.const 0 0
