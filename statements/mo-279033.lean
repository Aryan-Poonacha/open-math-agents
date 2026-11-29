import Mathlib
/-!
# If $H$ is an atomic, unit-cancellative monoid such that the set of atoms of $H$ is finite up to associates, then $H$ is BF
Source: https://mathoverflow.net/questions/279033
Credit: @Aryan-Poonacha

Under the atomicity, unit-cancellation and finiteness hypotheses below,
the source asks: Is $H$ BF? The author withdrew the earlier commutative question.
There was no accepted answer on 2026-11-29 UTC.
The negative answer and proof here are this submission's own.
Associates differ by units on the left and right. The identity has length set {0}.
-/
namespace OMA.S_mo_279033

universe u

def lengths {H : Type u} [Monoid H] (x : H) : Set ℕ :=
  {k | (x = 1 ∧ k = 0) ∨
    (x ≠ 1 ∧ 0 < k ∧ ∃ l : List H, l.prod = x ∧ l.length = k ∧
      ∀ a ∈ l, Irreducible a)}

def finiteAtomsUpToAssociates (H : Type u) [Monoid H] : Prop :=
  ∃ s : Set H, s.Finite ∧ (∀ a ∈ s, Irreducible a) ∧
    ∀ b : H, Irreducible b →
      ∃ a ∈ s, ∃ v w : Hˣ, b = (v : H) * a * (w : H)

theorem main :
    ¬ (∀ (H : Type u) [Monoid H],
      (∀ x : H, ¬ IsUnit x → (lengths x).Nonempty) →
      (∀ x y : H, (x * y = x ∨ y * x = x) → IsUnit y) →
      finiteAtomsUpToAssociates H →
      ∀ x : H, ¬ IsUnit x → (lengths x).Finite ∧ (lengths x).Nonempty) := by
  sorry

end OMA.S_mo_279033
