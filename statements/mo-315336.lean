import Mathlib
/-!
# Paths between oriented bases with prescribed column spaces
Source: https://mathoverflow.net/questions/315336
Credit: @Aryan-Poonacha

The author asks: I am wondering whether $U$ is connected with $W$ in the sense: there is a path $\gamma = \gamma_1 \times \gamma_2 \times \dots \times \gamma_n$, where each $\gamma_j: [0,1] \to V_j$ is a continuous path connecting $v_j$ and $w_j$ in $V_j$ and for each $t$: $\gamma(t)$ forms a basis for $\mathbb R^n$. We assume the basis $\{v_j\}$ and $\{w_j\}$ have the same orientation.
Answer: yes. I read the MathOverflow question and its comment on
2026-11-29 UTC. It had no answers and no accepted answer. The real-case
answer and argument are this submission's own. The comment discusses the
complex case. The later question restates the same path requirement.

Collections are selected by distinct indices. The columns of U are the starting vectors called v_j in the path question.
-/
namespace OMA.S_mo_315336

theorem main : ∀ (n m : ℕ), 2 ≤ m → m < n →
    ∀ (V : Fin n → Submodule ℝ (Fin n → ℝ)),
    (∀ j, Module.finrank ℝ (V j) = m) →
    (∀ s : Finset (Fin n), s.card = (n + m - 1) / m → s.sup V = ⊤) →
    ∀ (U W : Matrix (Fin n) (Fin n) ℝ),
    (∀ j, (fun i => U i j) ∈ V j) → (∀ j, (fun i => W i j) ∈ V j) →
    0 < U.det * W.det →
    ∃ γ : Path U W, ∀ t, (γ t).det ≠ 0 ∧ ∀ j, (fun i => γ t i j) ∈ V j := by
  sorry

end OMA.S_mo_315336
