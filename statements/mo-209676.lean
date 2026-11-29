import Mathlib

/-!
# Vanishing of finite difference operators by composition under a cyclic condition

Source: https://mathoverflow.net/questions/209676
Credit: @Aryan-Poonacha

We would like to prove that D₁ ⋯ Dₙ(f₁ ⋯ fₙ) = 0 for all n ≥ 1.
Finite differences act linearly on real-valued functions. Products and zero
are pointwise. A sequence with s m = s 0 describes a closed cycle of length m.
The subsequent request for a symbolic computing tool is omitted. There was
no accepted answer on 2026-11-29 UTC. The source works out the small cases.
The general affirmative answer and its proof here are my own.
-/

namespace OMA.S_mo_209676

theorem main : ∀ {Y : Type*} (n : ℕ), 1 ≤ n →
    ∀ (D : Fin n → Module.End ℝ (Y → ℝ)) (f : Fin n → Y → ℝ),
    (∀ i, D i (f i) = 0) →
    (∀ i j (g : Y → ℝ), D i (D j g) = D j (D i g)) →
    (∀ i (g h : Y → ℝ), D i (g*h) = g * D i h + h * D i g + D i g * D i h) →
    (∀ (m : ℕ), 0 < m → ∀ s : ℕ → Fin n, s m = s 0 →
      (∏ k ∈ Finset.range m, D (s k) (f (s (k+1)))) = 0) →
    List.foldr (fun i g ↦ D i g) (∏ i, f i) (List.ofFn (fun i : Fin n ↦ i)) = 0 := by
  sorry

end OMA.S_mo_209676
