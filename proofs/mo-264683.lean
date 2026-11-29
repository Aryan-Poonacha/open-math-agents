import OMAStatements.S_mo_264683

open OMA.S_mo_264683 MeasureTheory Set InnerProductSpace ContinuousLinearMap

namespace CompactOrbit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Type*} [TopologicalSpace G] (L : G → E ≃ₗᵢ[ℂ] E)

def orb (T : E →L[ℂ] E) (s : G) : E →L[ℂ] E :=
  ((L s : E →L[ℂ] E).comp T).comp ((L s).symm : E →L[ℂ] E)

omit [CompleteSpace E] [TopologicalSpace G] in
lemma orbit_dist (T R : E →L[ℂ] E) (s : G) :
    dist (orb L T s) (orb L R s) = ‖T-R‖ := by
  rw [dist_eq_norm]
  simp only [orb,← sub_comp,← comp_sub,opNorm_comp_linearIsometryEquiv,opNorm_linearIsometryEquiv_comp]

lemma finite_cont (hL : ∀ x, Continuous (fun s => L s x)) (U : Submodule ℂ E)
    [FiniteDimensional ℂ U] (T : E →L[ℂ] E) :
    Continuous (orb L (U.starProjection.comp T)) := by
  let b := stdOrthonormalBasis ℂ U
  have hr (x y : E) : Continuous (fun s => rankOne ℂ (L s x) (L s y)) :=
    (smulRightL ℂ E E).continuous₂.comp (((innerSL ℂ).continuous.comp (hL y)).prodMk (hL x))
  have hfun : orb L (U.starProjection.comp T) = fun s =>
      ∑ i, rankOne ℂ (L s (b i)) (L s (T.adjoint (b i))) := by
    funext s
    rw [orb,b.starProjection_eq_sum_rankOne]
    simp only [finsetSum_comp,comp_finsetSum,rankOne_comp,comp_rankOne,
      LinearIsometryEquiv.adjoint_eq_symm,LinearIsometryEquiv.symm_symm]
    rfl
  rw [hfun]
  exact continuous_finsetSum _ (fun i _ => hr _ _)

lemma norm_cont (hL : ∀ x, Continuous (fun s => L s x)) (T : E →L[ℂ] E)
    (hT : IsCompactOperator T) : Continuous (orb L T) := by
  classical
  apply continuous_of_uniform_approx_of_continuous
  intro v hv
  obtain ⟨ε,hε,hv'⟩ := Metric.uniformity_basis_dist.mem_iff.mp hv
  obtain ⟨K,hK,hTK⟩ := hT.image_closedBall_subset_compact 1
  obtain ⟨D,_,hD,hcover⟩ := finite_cover_balls_of_compact hK (half_pos hε)
  let U := Submodule.span ℂ D
  let : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ hD
  refine ⟨orb L (U.starProjection.comp T),finite_cont L hL U T,fun s => hv' ?_⟩
  change dist (orb L T s) (orb L (U.starProjection.comp T) s) < ε
  rw [orbit_dist]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply opNorm_le_of_unit_norm (half_pos hε).le
  intro x hx
  have hTx := hcover (hTK ⟨x,by simpa [Metric.mem_closedBall,dist_zero_right] using hx.le,rfl⟩)
  obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp hTx
  change ‖T x - U.starProjection (T x)‖ ≤ ε/2
  rw [Submodule.starProjection_minimal]
  refine (ciInf_le ⟨0,Set.forall_mem_range.mpr (fun _ => norm_nonneg _)⟩
    (⟨y,Submodule.subset_span hy⟩ : U)).trans ?_
  simpa only [dist_eq_norm] using (le_of_lt hd : dist (T x) y ≤ ε/2)

end CompactOrbit

theorem OMA.solution : type_of% @OMA.S_mo_264683.main := by
  intro G _ _ _ _ _ _ _ T hT
  apply CompactOrbit.norm_cont (regular G) _ T hT
  intro x
  change Continuous (fun s : G => DomMulAct.mk s⁻¹ • x)
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  exact (DomMulAct.continuous_mk.comp continuous_inv).smul continuous_const
