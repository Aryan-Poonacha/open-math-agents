import OMAStatements.S_mo_309522

namespace CommCalculation
open OMA.S_mo_309522

theorem product {d : ℕ} (k : Fin d) {a f : Space d → ℂ} {x : Space d}
    (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) :
    D k (a*f) x = a x * D k f x + f x * D k a x := by
  simp [D, fderiv_mul ha hf]

theorem commutator {d : ℕ} (k : Fin d) {a b f : Space d → ℂ} {x : Space d}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hf : DifferentiableAt ℝ f x) : comm k b a f x = -2 * b x * D k a x * f x := by
  simp only [OMA.S_mo_309522.comm,OMA.S_mo_309522.L,Pi.mul_apply,Pi.add_apply,Pi.sub_apply, product k hb (ha.mul hf),
    product k ha hf, product k hb hf]
  ring

end CommCalculation

open OMA.S_mo_309522 CommCalculation in
theorem OMA.solution : type_of% @OMA.S_mo_309522.main := by
  intro d k W f hW hf _
  dsimp only
  let w := fun i (x : Space d) => (W i x : ℂ)
  have hw (i : Fin d) : ContDiff ℝ 2 (w i) := Complex.ofRealCLM.contDiff.comp (hW i)
  have hd (i : Fin d) : ContDiff ℝ 1 (D i (w i)) :=
    ((hw i).contDiff_fderiv_apply (m := 1) (by norm_num)).comp
      (contDiff_id.prodMk contDiff_const)
  intro x
  have ha (i : Fin d) := (hw i).differentiable (by norm_num) x
  have hb (i : Fin d) := (hd i).differentiable (by norm_num) x
  have hs := DifferentiableAt.fun_sum (u := Finset.univ) (fun i _ => (ha i).pow 2)
  simp only [Pi.pow_apply] at hs
  have hv := DifferentiableAt.fun_sum (u := Finset.univ) (fun i _ => hb i)
  have hf' := hf.differentiable (by simp) x
  rw [commutator k hs (ha k) hf', commutator k hv (ha k) hf']
  change _ - -2 * w k x * (fderiv ℝ (fun y => ∑ i, D i (w i) y) x (Pi.single k 1)) * f x = _
  rw [fderiv_fun_sum (fun i _ => hb i), ContinuousLinearMap.sum_apply]
  change _ - -2*w k x*(∑ i, D k (D i (w i)) x)*f x = _
  ring
