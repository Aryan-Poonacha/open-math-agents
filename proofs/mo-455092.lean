import OMAStatements.S_mo_455092

namespace OMA.Mo455092

abbrev G := Multiplicative (ZMod 3)
def a : G := Multiplicative.ofAdd 1

theorem impossible [TopologicalSpace G] [DiscreteTopology G] (C : Subgroup G) :
    ¬ Nonempty ({b : G // ∃ h : G ≃ₜ G, ∀ x, h (a*x) = b*h x} ≃ ↥C) := by
  rintro ⟨e⟩
  let S : Set G := {b | ∃ h : G ≃ₜ G, ∀ x, h (a*x) = b*h x}
  have ha : a ≠ 1 := by decide
  have he : S = {a,a⁻¹} := by
    ext b
    constructor
    · rintro ⟨h,hh⟩
      have hn : b ≠ 1 := by
        intro h1; subst b
        exact ha (h.injective (by simpa using hh 1))
      have all : ∀ x : G, x = 1 ∨ x = a ∨ x = a⁻¹ := by decide
      exact (all b).resolve_left hn
    · rintro (rfl|h)
      · exact ⟨Homeomorph.refl G,fun _ => rfl⟩
      · change b = a⁻¹ at h
        subst b
        let H : G ≃ₜ G := { Equiv.inv G with
          continuous_toFun := continuous_of_discreteTopology
          continuous_invFun := continuous_of_discreteTopology }
        exact ⟨H,fun x => by change (a*x)⁻¹ = a⁻¹*x⁻¹; simp [mul_comm]⟩
  have hc := Nat.card_congr e
  change Nat.card S = Nat.card C at hc
  rw [Nat.card_coe_set_eq,he,Set.ncard_pair (by decide : a ≠ a⁻¹)] at hc
  have hdiv := C.card_subgroup_dvd_card
  have size : Nat.card G = 3 := by rw [Nat.card_eq_fintype_card]; decide
  rw [← hc,size] at hdiv
  exact (by decide : ¬ 2 ∣ 3) hdiv

end OMA.Mo455092

open OMA.Mo455092

theorem OMA.solution : type_of% @OMA.S_mo_455092.main := by
  intro h
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨C,e⟩ := h G a
  exact impossible C e
