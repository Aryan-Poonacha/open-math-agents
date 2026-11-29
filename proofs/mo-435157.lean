import OMAStatements.S_mo_435157

open OMA.S_mo_435157 Set TopologicalSpace Metric

noncomputable section
namespace ShortSimplex

private abbrev E := Fin 3 → ℝ
private def S : Set E := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}
private abbrev X := ↥S
private abbrev C := NonemptyCompacts X

private theorem compactS : CompactSpace X := by
  apply isCompact_iff_compactSpace.mp
  have hclosed : IsClosed S := by
    have h : IsClosed {x : E | ∀ i, 0 ≤ x i} := by
      have hc : IsClosed (⋂ i : Fin 3, {x : E | 0 ≤ x i}) :=
        isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      simpa only [ofPred_forall] using hc
    exact h.inter (isClosed_le (by fun_prop : Continuous (fun x : E => ∑ i, x i)) continuous_const)
  apply (isCompact_Icc (α := E) (a := 0) (b := 1)).of_isClosed_subset hclosed
  intro x hx
  exact ⟨hx.1, fun i => (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2⟩

private theorem geo : geodesic X := by
  have convexS : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    constructor
    · intro i
      exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · change ∑ i, (a * x i + b * y i) ≤ 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb]
  intro x y
  let γ (t : Icc (0:ℝ) 1) : X := ⟨AffineMap.lineMap x.val y.val t.val,
    convexS.lineMap_mem x.property y.property t.property⟩
  refine ⟨γ, Subtype.ext (by simp [γ]), Subtype.ext (by simp [γ]), ?_⟩
  intro s t
  exact dist_lineMap_lineMap x.val y.val s.val t.val

private theorem attained (A : C) (i : Fin 3) :
    ∃ x ∈ (A : Set X), ∀ y ∈ (A : Set X), x.val i ≤ y.val i :=
  A.isCompact.exists_isMinOn A.nonempty ((continuous_apply i).comp continuous_subtype_val).continuousOn

private def minPt (A : C) (i : Fin 3) := (attained A i).choose
private def select (A : C) : X := ⟨fun i => (minPt A i).val i, by
  obtain ⟨x,hx⟩ := A.nonempty
  exact ⟨fun i => (minPt A i).property.1 i, (Finset.sum_le_sum fun i _ =>
    (attained A i).choose_spec.2 x hx).trans x.property.2⟩⟩

private theorem bound (A B : C) (i : Fin 3) : (select B).val i - (select A).val i ≤ dist A B := by
  let x := minPt A i
  obtain ⟨y, hy, heq⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
  have he : dist x y ≤ dist A B := by
    rw [← heq, NonemptyCompacts.dist_eq]
    exact infDist_le_hausdorffDist_of_mem (attained A i).choose_spec.1 (edist_ne_top A B)
  have h := (dist_pi_le_iff dist_nonneg).mp (show dist x.val y.val ≤ dist x y from le_rfl) i
  rw [Real.dist_eq] at h
  have hl : (select B).val i ≤ y.val i := (attained B i).choose_spec.2 y hy
  change (select B).val i - x.val i ≤ _
  linarith [(abs_le.mp h).1]

private theorem niceS : nice X := by
  refine ⟨select, LipschitzWith.mk_one (fun A B => ?_), ?_⟩
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    rw [Real.dist_eq, abs_le]
    have h₁ := bound A B i
    have h₂ := bound B A i
    rw [dist_comm B A] at h₂
    constructor <;> linarith
  · intro x A he
    apply Subtype.ext
    funext i
    have hm : minPt A i ∈ (A : Set X) := (attained A i).choose_spec.1
    rw [he, mem_singleton_iff] at hm
    change (minPt A i).val i = x.val i
    exact congrArg (fun y : X => y.val i) hm

private def vertex (i : Fin 3) : E := fun j => if j = i then 1 else 0

private theorem noninj : ¬ metricInjective X := by
  intro hh
  let V := range vertex
  have hsub : V ⊆ S := by
    rintro _ ⟨i,rfl⟩
    exact ⟨fun j => by simp [vertex]; split <;> norm_num, by simp [vertex]⟩
  let f (a : V) : X := ⟨a.val, hsub a.property⟩
  obtain ⟨g, hg, extn⟩ := hh E V f (LipschitzWith.mk_one (fun _ _ => le_rfl))
  let m : E := fun _ => 1/2
  have half (i : Fin 3) : 1/2 ≤ (g m).val i := by
    have hd : dist m (vertex i) ≤ 1/2 := by
      apply (dist_pi_le_iff (by norm_num)).mpr
      intro j
      simp [Real.dist_eq, m, vertex]
      split <;> norm_num
    have h := (hg.dist_le_mul m (vertex i)).trans (show _ ≤ 1/2 by simpa using hd)
    have hgi := extn (⟨vertex i, ⟨i,rfl⟩⟩ : V)
    rw [hgi] at h
    have hz := (dist_pi_le_iff (by norm_num)).mp (show dist (g m).val (vertex i) ≤ 1/2 from h) i
    simp [vertex, Real.dist_eq, abs_le] at hz
    linarith
  have h := (g m).property.2
  rw [Fin.sum_univ_three] at h
  linarith [half 0,half 1,half 2]

end ShortSimplex

open ShortSimplex

theorem OMA.solution : type_of% @OMA.S_mo_435157.main :=
  ⟨X, inferInstance, niceS, compactS, geo, noninj⟩
