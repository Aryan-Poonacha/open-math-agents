import OMAStatements.S_mo_95159
open CategoryTheory CategoryTheory.Limits
open scoped DualNumber Topology

namespace DualExample

variable (K : Type) [Field K]

theorem singular : ¬ IsRegularRing (DualNumber K) := by
  intro h
  have hl := IsRegularLocalRing.of_isRegularRing_of_isLocalRing (DualNumber K)
  have hz : Ring.KrullDimLE 0 (DualNumber K) := by
    apply ((Ring.krullDimLE_zero_and_isLocalRing_tfae (DualNumber K)).out 2 0 rfl rfl |>.mp ?_).1
    intro x
    exact ⟨fun a => a.not_isUnit, fun a => (TrivSqZeroExt.isUnit_or_isNilpotent x).resolve_left a⟩
  have he : (ε : DualNumber K) ≠ 0 := by
    intro he
    have := congrArg TrivSqZeroExt.snd he
    simp at this
  have hdim := hl.spanFinrank_maximalIdeal
  rw [DualNumber.maximalIdeal_eq_span_singleton_eps, Submodule.spanFinrank_singleton he,
      ringKrullDimZero_iff_ringKrullDim_eq_zero.mp hz] at hdim
  norm_num at hdim

theorem ft : Algebra.FiniteType K (DualNumber K) := by
  classical
  refine ⟨⟨{ε}, eq_top_iff.mpr ?_⟩⟩
  intro x hx
  let B := Algebra.adjoin K (({ε} : Finset (DualNumber K)) : Set (DualNumber K))
  have hε : (ε : DualNumber K) ∈ B := Algebra.subset_adjoin (by simp)
  change x ∈ B
  rw [← x.inl_fst_add_inr_snd_eq, DualNumber.inr_eq_smul_eps]
  exact B.add_mem (B.algebraMap_mem x.fst) (B.smul_mem hε x.snd)


noncomputable def proj : DualNumber K →ₐ[K] K := TrivSqZeroExt.fstHom K K K

noncomputable def stepMap : DualNumber K →ₐ[K] DualNumber K :=
  (Algebra.ofId K (DualNumber K)).comp (proj K)

noncomputable def diagram : ℕ ⥤ CommAlgCat.{0} K where
  obj _ := CommAlgCat.of K (DualNumber K)
  map {i j} _ := if i = j then 𝟙 _ else CommAlgCat.ofHom (stepMap K)
  map_id _ := if_pos rfl
  map_comp {i j k} f g := by
    have hij := leOfHom f
    have hjk := leOfHom g
    by_cases h : i = j
    · subst j
      simp
    by_cases h' : j = k
    · subst k
      simp
    have h'' : i ≠ k := by omega
    simp only [if_neg h, if_neg h', if_neg h'']
    rfl

noncomputable def coc : Cocone (diagram K) where
  pt := CommAlgCat.of K K
  ι := {
    app := fun _ => CommAlgCat.ofHom (proj K)
    naturality := by
      intro i j f
      change (if i = j then 𝟙 _ else CommAlgCat.ofHom (stepMap K)) ≫ _ = _ ≫ 𝟙 _
      split
      · simp
      · rfl
  }

noncomputable def universal : IsColimit (coc K) where
  desc s := CommAlgCat.ofHom (Algebra.ofId K s.pt)
  fac s i := by
    have e := s.w (homOfLE (Nat.le_succ i))
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    have ex := congrArg (fun f : (diagram K).obj i ⟶ s.pt => f.hom x) e
    change (s.ι.app (i+1)).hom
      (((if i = i+1 then 𝟙 _ else CommAlgCat.ofHom (stepMap K)) :
        CommAlgCat.of K (DualNumber K) ⟶ _) x) = (s.ι.app i).hom x at ex
    rw [if_neg (Nat.ne_of_lt (Nat.lt_succ_self i))] at ex
    change algebraMap K s.pt (TrivSqZeroExt.fst x) = (s.ι.app i).hom x
    rw [← ex]
    exact ((s.ι.app (i+1)).hom.commutes (TrivSqZeroExt.fst x)).symm
  uniq s m _ := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    exact m.hom.commutes x

end DualExample

theorem OMA.solution : type_of% @OMA.S_mo_95159.main := by
  intro h
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hnd : ¬ DiscreteTopology ℚ_[3] := by
    intro hd
    exact (inferInstance : Filter.NeBot (𝓝[≠] (0 : ℚ_[3]))).ne (discreteTopology_iff_nhds_ne.mp hd 0)
  have he := h ℚ_[3] hnd (DualExample.diagram ℚ_[3]) (DualExample.coc ℚ_[3])
    (fun _ => DualExample.ft ℚ_[3]) (DualExample.universal ℚ_[3])
  exact DualExample.singular ℚ_[3] (he.mp (inferInstanceAs (IsRegularRing ℚ_[3])) 0)
