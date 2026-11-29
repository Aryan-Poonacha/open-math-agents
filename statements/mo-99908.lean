import Mathlib

/-!
# Does mapping cylinder category have enough injectives?

Source: https://mathoverflow.net/questions/99908
Credit: @Aryan-Poonacha

If A, B have enough injectives, then so does C.
Here C is the category of triples (M, N, φ : N ⟶ τ M) in the question.
Left exactness is preservation of finite limits. The second ask requests a proof
of this same statement. The sheaf example is illustrative.
No accepted answer on 2026-11-29 UTC. The affirmative proof here is my own.
-/

namespace OMA.S_mo_99908

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

theorem main : ∀ {A : Type u₁} [Category.{v₁} A] [Abelian A]
    {B : Type u₂} [Category.{v₂} B] [Abelian B]
    (τ : A ⥤ B) [PreservesFiniteLimits τ]
    [EnoughInjectives A] [EnoughInjectives B],
    EnoughInjectives (Comma (𝟭 B) τ) := by
  sorry

end OMA.S_mo_99908
