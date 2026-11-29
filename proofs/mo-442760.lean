import OMAStatements.S_mo_442760

open IsLocalRing Polynomial Valuation MonoidWithZeroHom.ValueGroup₀
open scoped Polynomial NNReal
namespace OMA.S_mo_442760

variable (p : ℕ) [Fact p.Prime]

private noncomputable abbrev O := PadicComplexInt p
private abbrev κ := ResidueField (O p)

private theorem norm_val (x : ℂ_[p]) : ‖x‖ = (Valued.v x : ℝ≥0) := by
  rw [PadicComplex.norm_eq_norm,Valuation.norm_def,PadicComplex.RankOne.hom_eq_embedding,
    embedding_restrict]

private theorem inO (x : ℂ_[p]) : x ∈ O p ↔ ‖x‖ ≤ 1 := by
  change Valued.v x ≤ 1 ↔ _
  rw [norm_val]
  rfl

private theorem red_zero (x : O p) : residue (O p) x = 0 ↔ ‖(x:ℂ_[p])‖ < 1 := by
  rw [residue_eq_zero_iff,norm_val]
  exact (PadicComplex.valued p).v.mem_maximalIdeal_iff

private noncomputable def incl : ℤ_[p] →+* O p :=
  ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).codRestrict (O p).toSubring (fun x => by
    apply (inO p _).mpr
    exact (PadicComplex.norm_extends' p (x : ℚ_[p])).le.trans x.2)

private theorem incl_val (x : ℤ_[p]) : ((incl p x : O p) : ℂ_[p]) =
    algebraMap ℚ_[p] ℂ_[p] (x:ℚ_[p]) := rfl

private instance : IsLocalHom (incl p) := by
  constructor
  intro x hx
  apply (PadicInt.isUnit_iff).mpr
  have hne := (residue_ne_zero_iff_isUnit (incl p x)).mpr hx
  have hnorm := mt (red_zero p (incl p x)).mpr hne
  rw [incl_val,show ‖algebraMap ℚ_[p] ℂ_[p] (x:ℚ_[p])‖ = ‖(x:ℚ_[p])‖ from
    PadicComplex.norm_extends' p _] at hnorm
  exact le_antisymm x.2 (le_of_not_gt hnorm)

private theorem dense_lift (b : O p) :
    ∃ (a : PadicAlgCl p) (ha : (a : ℂ_[p]) ∈ O p),
      residue (O p) ⟨a,ha⟩ = residue (O p) b := by
  obtain ⟨a,ha⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt (b : ℂ_[p])
    (show (0:ℝ) < 1 by norm_num)
  have hd : ‖(a : ℂ_[p]) - b‖ < 1 := by simpa [dist_eq_norm,norm_sub_rev] using ha
  have hle : ‖(a : ℂ_[p])‖ ≤ 1 := by
    have h := PadicComplex.isNonarchimedean p ((a : ℂ_[p]) - b) b
    simp only [sub_add_cancel] at h
    exact h.trans (max_le hd.le ((inO p _).mp b.2))
  let z : O p := ⟨a,(inO p _).mpr hle⟩
  refine ⟨a,z.2,sub_eq_zero.mp ?_⟩
  change residue (O p) z - residue (O p) b = 0
  rw [← _root_.map_sub,red_zero]
  exact hd

private theorem closed_residue : IsAlgClosed (κ p) := by
  apply IsAlgClosed.of_exists_root
  intro P hm hir
  have hl := Polynomial.lifts_iff_coeff_lifts (f := residue (O p)) P |>.mpr
    (fun n => residue_surjective _)
  obtain ⟨Q,hQP,hdeg,hmon⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hm
  let j := algebraMap (O p) ℂ_[p]
  have hpos : (Q.map j).degree ≠ 0 := by
    rw [hmon.degree_map,hdeg]
    exact (degree_pos_of_irreducible hir).ne'
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (Q.map j) hpos
  have hxi : IsIntegral (O p) x := ⟨Q,hmon,by simpa [IsRoot,aeval_def,j] using hx⟩
  let z : O p := ⟨x,(PadicComplexInt.integers p).isIntegral_iff_v_le_one.mp hxi⟩
  have hz : Q.eval z = 0 := by
    apply_fun j using (show Function.Injective j from Subtype.val_injective)
    rw [map_zero,← eval₂_hom,eval₂_eq_eval_map]
    exact hx
  refine ⟨residue (O p) z,?_⟩
  rw [← hQP,eval_map,eval₂_hom,hz,map_zero]

end OMA.S_mo_442760

namespace OMA.S_mo_442760

variable (p : ℕ) [Fact p.Prime]

private noncomputable def baseMap : ResidueField ℤ_[p] →+* κ p := ResidueField.map (incl p)

private theorem residue_alg :
    let := (baseMap p).toAlgebra
    Algebra.IsAlgebraic (ResidueField ℤ_[p]) (κ p) := by
  let := (baseMap p).toAlgebra
  constructor
  intro y
  obtain ⟨b,rfl⟩ := residue_surjective y
  obtain ⟨a,ha,har⟩ := dense_lift p b
  let z : O p := ⟨a,ha⟩
  have ha1 : ‖a‖ ≤ 1 := by
    rw [← PadicComplex.norm_extends p a]
    exact (inO p _).mp ha
  let P := minpoly ℚ_[p] a
  have hmon : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral a)
  have hcoeff : ∀ n, ‖P.coeff n‖ ≤ 1 := (spectralValue_le_one_iff hmon).mp ha1
  have hl : P ∈ Polynomial.lifts (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) :=
    P.lifts_iff_coeff_lifts.mpr fun n => ⟨⟨_,hcoeff n⟩,rfl⟩
  obtain ⟨Q,hQ,_,hqmon⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hmon
  let j := algebraMap (O p) ℂ_[p]
  have poly_eq : (Q.map (incl p)).map j = P.map (algebraMap ℚ_[p] ℂ_[p]) := by
    rw [← hQ,map_map,map_map]
    rfl
  have hzero : (Q.map (incl p)).eval z = 0 := by
    apply_fun j using (show Function.Injective j from Subtype.val_injective)
    rw [map_zero,← eval₂_hom,eval₂_eq_eval_map,poly_eq,eval_map_algebraMap]
    change aeval (algebraMap (PadicAlgCl p) ℂ_[p] a) (minpoly ℚ_[p] a) = 0
    rw [aeval_algebraMap_apply,minpoly.aeval,map_zero]
  refine ⟨Q.map (residue ℤ_[p]),(hqmon.map _).ne_zero,?_⟩
  rw [← har,← eval_map_algebraMap,map_map]
  change (Q.map ((baseMap p).comp (residue ℤ_[p]))).eval (residue (O p) z) = 0
  have hcomp : (baseMap p).comp (residue ℤ_[p]) = (residue (O p)).comp (incl p) := rfl
  rw [hcomp,← map_map,eval_map,eval₂_hom,hzero,map_zero]

end OMA.S_mo_442760

open OMA.S_mo_442760 in
theorem OMA.solution : type_of% @OMA.S_mo_442760.main := by
  intro p h
  let := (baseMap p).toAlgebra
  let : IsAlgClosure (ResidueField ℤ_[p]) (κ p) := ⟨closed_residue p,residue_alg p⟩
  exact ⟨IsAlgClosure.equivOfEquiv (κ p) (AlgebraicClosure (ZMod p)) (PadicInt.residueField (p := p))⟩
