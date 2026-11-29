import Mathlib

/-!
# Coercivity for functional and complete orthonormal system
Source: https://mathoverflow.net/questions/164141
Credit: @Aryan-Poonacha

On the finite real interval each Sobolev class has a unique absolutely continuous
representative. I specify it by its initial value and its square-integrable derivative.
The two functionals are both noncoercive for the full Sobolev norm. In particular,
coercivity of J on each fixed basis line does not imply coercivity on the whole space.
-/

namespace OMA.S_mo_164141

open MeasureTheory Set Filter

def domain : Set ℝ := Ioc 0 Real.pi

noncomputable def primitive (a : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  a + ∫ t in Ioc 0 x, v t

noncomputable def sobolevNorm (a : ℝ) (v : ℝ → ℝ) : ℝ :=
  Real.sqrt ((∫ x in domain, (primitive a v x)^2) + ∫ x in domain, (v x)^2)

def Coercive (F : ℝ → (ℝ → ℝ) → ℝ) : Prop :=
  ∀ (a : ℕ → ℝ) (v : ℕ → ℝ → ℝ), (∀ n, MemLp (v n) 2 (volume.restrict domain)) →
    Tendsto (fun n => sobolevNorm (a n) (v n)) atTop atTop →
    Tendsto (fun n => F (a n) (v n)) atTop atTop

theorem main :
    (¬ Coercive (fun a v => (∫ x in domain, (primitive a v x)^2) / 2)) ∧
    (¬ Coercive (fun a v => ∫ x in domain, Real.sqrt ((v x)^2 + (primitive a v x)^2))) := by
  sorry

end OMA.S_mo_164141
