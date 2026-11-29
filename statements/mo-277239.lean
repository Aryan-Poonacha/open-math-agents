import Mathlib

/-!
# A contractible space which is not a H-space
Source: https://mathoverflow.net/questions/277239
Credit: @Aryan-Poonacha
Is there some example of a contractible space which no admit a multiplication with strict unit?
There are no further asks. The question had no accepted answer on 2026-11-29. This submission constructs its own example and proof.
The question allows arbitrary topological spaces. A strict unit satisfies both
unit equations at every point for a jointly continuous multiplication.
-/

namespace OMA.S_mo_277239

theorem main :
    ∃ X : TopCat.{0}, ContractibleSpace X ∧
      ¬ (∃ (m : ContinuousMap (X × X) X) (e : X),
        ∀ x : X, m (e, x) = x ∧ m (x, e) = x) := by
  sorry

end OMA.S_mo_277239
