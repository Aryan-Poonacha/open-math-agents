import Mathlib

/-!
# First order linear ODE with some decay condition

Source: https://mathoverflow.net/questions/281596
Credit: @Aryan-Poonacha
I see that this is just a first-order linear ODE and hence solutions exist globally, but I don't see why there must be a solution converging to $1$. There is no justification in the paper. How do we prove this?
Yes. I read the question and its displayed comments on 2026-11-29 UTC.
There was no accepted answer. Weisbrot confirmed to Piyush Grover
(2017-09-20) that 1 denotes the identity. I use the maximum entry
norm and entrywise convergence, equivalent to the matrix conditions
in finite dimension. The answer follows the assertion attributed to
Kronheimer in the question. The proof argument is this submission's own.
-/

namespace OMA.S_mo_281596

theorem main :
  ∀ (n : ℕ) (α : ℝ → Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ)
    (hs : ∀ (i j : Fin n) (k : ℕ), ContDiff ℝ k (fun t => α t i j))
    (hdec : ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ (t : ℝ) (i j : Fin n),
      ‖α t i j - Matrix.diagonal d i j‖ < C * Real.exp (-a * t)),
    ∃ g : ℝ → (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (∀ (t : ℝ) (i j : Fin n), DifferentiableAt ℝ
        (fun u => (g u : Matrix (Fin n) (Fin n) ℂ) i j) t) ∧
      (∀ t : ℝ,
        (g t : Matrix (Fin n) (Fin n) ℂ) * α t *
            (↑((g t)⁻¹) : Matrix (Fin n) (Fin n) ℂ) -
          (Matrix.of (fun i j : Fin n => deriv
            (fun u => (g u : Matrix (Fin n) (Fin n) ℂ) i j) t) :
              Matrix (Fin n) (Fin n) ℂ) *
            (↑((g t)⁻¹) : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal d) ∧
      ∀ i j : Fin n, Filter.Tendsto
        (fun t => (g t : Matrix (Fin n) (Fin n) ℂ) i j) Filter.atTop
        (nhds ((1 : Matrix (Fin n) (Fin n) ℂ) i j)) := by
  sorry

end OMA.S_mo_281596
