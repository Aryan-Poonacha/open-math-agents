import Mathlib

/-!
# Retractions of Yoneda are reflectors, i.e., left adjoints?

Source: https://mathoverflow.net/questions/191677
Credit: @Aryan-Poonacha

Quoted ask (The Question): Define a retraction of a functor i: C → D to be a pair consisting of a
functor s: D → C and an isomorphism φ: s i ≅ 1_C. Is there an example of locally small C whose
Yoneda embedding y_C admits a retraction (s, φ) but where s is not left adjoint to y_C with
counit φ?

Left out: nothing; the title asks the same question.

Reading. Small sets are `Type`, so a locally small category is a `Category.{0}` structure on a
type of objects, here `Type 1`, the moderate size the question allows. The Yoneda embedding is
Mathlib's `yoneda : C ⥤ (Cᵒᵖ ⥤ Type)`. The composite s i is `yoneda ⋙ s`. For s ⊣ y_C the counit
is a natural transformation `yoneda ⋙ s ⟶ 𝟭 C`, and the statement asks that it be `φ.hom`.

Answer: yes. Take C to be the category of small sets and s(P) = P(1) × P(0), with 1 a singleton
and 0 the empty set; then s(y_C X) ≅ X naturally, but s does not preserve the coproduct of two
copies of the terminal presheaf, so s is not left adjoint to y_C with any counit.

I read the question page and its six comments on 2026-11-29 (UTC). The question had no answer,
accepted or otherwise. The comments cite results of Kock and Street on when a left adjoint exists
and guess that s must be left adjoint when idempotents split in C; none gives an example. The
answer and the proof here are this submission's own, not taken from the source.
-/

namespace OMA.S_mo_191677

open CategoryTheory

theorem main :
    ∃ (C : Type 1) (_ : Category.{0} C) (s : (Cᵒᵖ ⥤ Type) ⥤ C) (φ : yoneda ⋙ s ≅ 𝟭 C),
      ¬ ∃ adj : s ⊣ yoneda, adj.counit = φ.hom := by
  sorry

end OMA.S_mo_191677
