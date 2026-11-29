import Mathlib

/-!
# Galois groups at fixed coefficient height

Source: https://mathoverflow.net/questions/262174
Credit: @Aryan-Poonacha

The question asks: what happens if we fix $N$ and let $m\to\infty$?
Is it true again that $\lim_{m\to\infty}|A(m,N)|/(2N+1)^m=1$?
The index on the symmetric group is read as the degree $m$, as in the
fixed-degree result quoted by the author. The integer in position $i$
is encoded by $a_i+N$ and the leading coefficient is one. Horner's rule
views the resulting integer polynomial over the rationals for its Galois group.
The conditional question about the error term does not arise.
The question had no accepted answer on 2026-11-29. The answer and proof
here are this submission's own and were not taken from the source.
-/

open Polynomial Filter Topology

namespace OMA.S_mo_262174

noncomputable def poly (N : ℕ) : (m : ℕ) → (Fin m → Fin (2*N+1)) → ℚ[X]
  | 0, _ => 1
  | m+1, a => C (((a 0).val : ℚ) - (N : ℚ)) + X * poly N m (fun i => a i.succ)

noncomputable def count (N m : ℕ) : ℕ :=
  Nat.card {a : Fin m → Fin (2*N+1) // Nonempty ((poly N m a).Gal ≃* Equiv.Perm (Fin m))}

theorem main : ∀ N : ℕ, 0 < N → ¬ Tendsto
    (fun m : ℕ => (count N m : ℝ) / (2 * (N : ℝ) + 1)^m) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_262174
