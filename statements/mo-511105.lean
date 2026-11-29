import Mathlib
/-!
# Whether the following analytic variety is trivial or not
Source: https://mathoverflow.net/questions/511105
Credit: @Aryan-Poonacha
A natural question is whether $X$ is discrete or not?
The question had no accepted answer on 2026-11-29. The answer and proof here are our own. There are no other asks.
The solution set carries the subspace topology from the usual product topology on ℂ³.
-/
namespace OMA.S_mo_511105

theorem main :
    DiscreteTopology {p : ℂ × ℂ × ℂ //
      Complex.sin (p.1 + p.2.1) = p.2.2 ∧
      Complex.sin (p.1 + p.2.2) = p.2.1 ∧
      Complex.sin (p.2.1 + p.2.2) = p.1} := by
  sorry

end OMA.S_mo_511105
