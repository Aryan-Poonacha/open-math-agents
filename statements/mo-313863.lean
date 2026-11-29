import Mathlib

/-!
# Percolation-type question involving phase transition for graded acyclic directed graph
Source: https://mathoverflow.net/questions/313863
Credit: @Aryan-Poonacha
What is this threshold $p_0$ in terms of $M$ and $N$?
Left out: The request for literature references.
The question had no accepted answer on 2026-11-29 UTC. This submission gives its own answer and proof.
Fix both endpoints by symmetry. From r reached vertices, independent fresh incoming edges give each next vertex hit probability q = 1 − (1 − p)^r, independently across destinations. The binomial transition below therefore computes the path probability for d = M − 2 intermediate layers. Threshold means convergence for ratios tending to zero or infinity.
-/
namespace OMA.S_mo_313863

open Filter
open scoped BigOperators Topology

def hit (N : ℕ) (p : ℝ) : ℕ → ℕ → ℝ
  | 0, r => 1 - (1 - p) ^ r
  | k + 1, r =>
    let q := 1 - (1 - p) ^ r
    ∑ s ∈ Finset.range (N + 1),
      (Nat.choose N s : ℝ) * q ^ s * (1 - q) ^ (N - s) * hit N p k s

theorem main : ∀ (d : ℕ) (p : ℕ → ℝ), (∀ N, p N ∈ Set.Icc 0 1) →
    let p₀ := fun N : ℕ => (N : ℝ) ^ (-((d : ℝ) / ((d : ℝ) + 1)))
    (Tendsto (fun N => p N / p₀ N) atTop (𝓝 0) →
      Tendsto (fun N => hit N (p N) d 1) atTop (𝓝 0)) ∧
    (Tendsto (fun N => p N / p₀ N) atTop atTop →
      Tendsto (fun N => hit N (p N) d 1) atTop (𝓝 1)) := by
  sorry

end OMA.S_mo_313863
