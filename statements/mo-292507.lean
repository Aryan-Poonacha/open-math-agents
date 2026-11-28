import Mathlib

/-!
# The Frobenius number of Hailong Dao's cyclic generators

Source: https://mathoverflow.net/questions/292507 (Hailong Dao, 2018).
Credit: @Aryan-Poonacha

The cyclic list has length `n + 2`, so it ranges over all lengths at least two.
Each generator sums the products of the first 0 through `n + 1` entries starting
at its index. The empty product contributes the constant term 1.

In 2026, jvvk gave a carrying proof that also removes the minimality assumption:
https://mathoverflow.net/a/516265. Here the question retains Dao's hypotheses.
-/

namespace OMA.S_mo_292507

def generator {n : ℕ} (a : Fin (n + 2) → ℕ) (i : Fin (n + 2)) : ℕ :=
  ∑ k ∈ Finset.range (n + 2), ∏ j ∈ Finset.range k, a (Fin.ofNat (n + 2) (i.val + j))

theorem main : ∀ (n : ℕ) (a : Fin (n + 2) → ℕ),
    (∀ i, 0 < a i) →
    Finset.univ.gcd (generator a) = 1 →
    (∀ i, generator a i ∉ AddSubmonoid.closure (generator a '' {j | j ≠ i})) →
    FrobeniusNumber ((n + 1) * ((∏ i, a i) - 1)) (Set.range (generator a)) := by
  sorry

end OMA.S_mo_292507
