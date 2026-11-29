import OMAStatements.S_mo_376807

open FirstOrder FirstOrder.Language OMA.S_mo_376807

private noncomputable def exactOrder (k : ℕ) : groupLanguage.Sentence :=
  Sentence.cardGe groupLanguage k ⊓ (Sentence.cardGe groupLanguage (k+1)).not

private theorem realizesOrder (G : Type*) [Group G] [Finite G] (k : ℕ) :
    (G ⊨ exactOrder k) ↔ Nat.card G = k := by
  letI := Fintype.ofFinite G
  simp only [exactOrder,Sentence.realize_inf,Sentence.realize_not,Sentence.realize_cardGe,
    Cardinal.mk_fintype,Nat.card_eq_fintype_card,Nat.cast_le]
  omega

private theorem realizesAny {ι : Type*} [Finite ι] (f : ι → groupLanguage.Sentence)
    (G : Type*) [Group G] : (G ⊨ Formula.iSup f) ↔ ∃ i, G ⊨ f i :=
  Formula.realize_iSup

theorem OMA.solution : type_of% @OMA.S_mo_376807.main := by
  classical
  intro fixed n _ A _ _ _
  let I := {k : Fin (n+1) // 0 < k.val ∧ Nat.card A ∣ k.val}
  have oneClause (k : I) := fixed k.val.val k.property.1 A k.property.2
  choose θ hθ using oneClause
  refine ⟨Formula.iSup (fun k : I => exactOrder k.val.val ⊓ θ k), ?_⟩
  intro G _ _ hG
  rw [realizesAny]
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨hg,ht⟩ := (Sentence.realize_inf G).mp h
    obtain ⟨K,hK,⟨e⟩⟩ := (hθ k G ((realizesOrder G _).mp hg)).mp ht
    letI := hK
    exact ⟨e.toMonoidHom.comp (QuotientGroup.mk' K), e.surjective.comp (QuotientGroup.mk'_surjective K)⟩
  · rintro ⟨π,hπ⟩
    let k : I := ⟨⟨Nat.card G,by omega⟩,Nat.card_pos,Subgroup.card_dvd_of_surjective π hπ⟩
    refine ⟨k,(Sentence.realize_inf G).mpr ⟨(realizesOrder G _).mpr rfl,(hθ k G rfl).mpr ?_⟩⟩
    exact ⟨π.ker,inferInstance,⟨QuotientGroup.quotientKerEquivOfSurjective π hπ⟩⟩
