import OMAStatements.S_mo_208316

namespace FrobeniusRows

open Matrix

private lemma dimension_dvd {k m : ℕ}
    (F : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ)
    (h1 : F 1 = 1) (hm : ∀ u v, F (u * v) = F u * F v) : k ∣ m := by
  classical
  let E (i j : Fin k) : Matrix (Fin k) (Fin k) ℂ := Matrix.single i j 1
  have em (i j l : Fin k) : E i j * E j l = E i l := by simp [E]
  have es : (∑ i, E i i) = 1 := Matrix.sum_single_one
  have ht (i j : Fin k) : (F (E i i)).trace = (F (E j j)).trace := by
    calc
      _ = (F (E i j) * F (E j i)).trace := by rw [← hm, em]
      _ = (F (E j i) * F (E i j)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by rw [← hm, em]
  have hsum : (∑ i, (F (E i i)).trace) = (m : ℂ) := by
    rw [← Matrix.trace_sum, ← map_sum, es, h1, Matrix.trace_one, Fintype.card_fin]
  cases k with
  | zero =>
    simp at hsum
    rw [zero_dvd_iff]
    exact_mod_cast hsum.symm
  | succ k =>
    let P := F (E 0 0)
    have hid : IsIdempotentElem P := by change F (E 0 0) * F (E 0 0) = _; rw [← hm, em]
    have hi : IsIdempotentElem (Matrix.toLinAlgEquiv' P) := by
      change Matrix.toLinAlgEquiv' P * Matrix.toLinAlgEquiv' P = Matrix.toLinAlgEquiv' P
      rw [← map_mul, show P * P = P from hid]
    let r := Module.finrank ℂ (LinearMap.range P.toLin')
    have hr : P.trace = (r : ℂ) := by
      rw [← Matrix.trace_toLin'_eq]
      exact ((LinearMap.isProj_range_iff_isIdempotentElem P.toLin').2 hi).trace
    have heq : ((k+1 : ℕ) : ℂ) * (r : ℂ) = (m : ℂ) := by
      calc
        _ = ∑ _i : Fin (k+1), (r : ℂ) := by simp
        _ = ∑ i, (F (E i i)).trace := Finset.sum_congr rfl fun i _ => hr.symm.trans (ht 0 i)
        _ = _ := hsum
    exact ⟨r, by exact_mod_cast heq.symm⟩

private abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Rows (m k : ℕ) := Sq m × Matrix (Fin m) (Fin k) ℂ

variable {m k : ℕ}

private noncomputable def topProd : Rows m k →ₗ[ℂ] Rows m k →ₗ[ℂ] Rows m k :=
  LinearMap.mk₂ ℂ (fun a b => (a.1 * b.1, a.1 * b.2))
    (by intro a b c; apply Prod.ext <;> simp [Matrix.add_mul])
    (by intro r a b; apply Prod.ext <;> simp [Matrix.smul_mul])
    (by intro a b c; apply Prod.ext <;> simp [Matrix.mul_add])
    (by intro r a b; apply Prod.ext <;> simp [Matrix.mul_smul])

private noncomputable def bottomAction : Sq k →ₗ[ℂ] Rows m k →ₗ[ℂ] Rows m k :=
  LinearMap.mk₂ ℂ (fun d b => (0, b.2 * d))
    (by intro a b c; apply Prod.ext <;> simp [Matrix.mul_add])
    (by intro r a b; apply Prod.ext <;> simp [Matrix.mul_smul])
    (by intro a b c; apply Prod.ext <;> simp [Matrix.add_mul])
    (by intro r a b; apply Prod.ext <;> simp [Matrix.smul_mul])

private noncomputable def rightProd (b z : Rows m k) (d : Sq k) : Rows m k :=
  topProd b z + bottomAction d b

private def Balanced (l : Module.Dual ℂ (Rows m k)) (z : Rows m k) (d : Sq k) : Prop :=
  ∀ b, l (topProd z b) = l (rightProd b z d)

private lemma product_balanced (l : Module.Dual ℂ (Rows m k)) {z w : Rows m k} {d e : Sq k}
    (hz : Balanced l z d) (hw : Balanced l w e) :
    Balanced l (rightProd z w e) (d * e) := by
  intro b
  have hL : topProd (rightProd z w e) b = topProd z (topProd w b) := by
    apply Prod.ext <;> simp [topProd, rightProd, bottomAction, Matrix.mul_assoc]
  have hM : rightProd (topProd w b) z d = topProd w (rightProd b z d) := by
    apply Prod.ext <;> simp [topProd, rightProd, bottomAction, Matrix.mul_assoc, Matrix.mul_add]
  have hR : rightProd (rightProd b z d) w e = rightProd b (rightProd z w e) (d * e) := by
    apply Prod.ext <;> simp [topProd, rightProd, bottomAction, Matrix.mul_assoc,
      Matrix.mul_add, Matrix.add_mul, add_assoc]
  rw [hL, hz, hM, hw, hR]

private lemma unit_balanced (l : Module.Dual ℂ (Rows m k)) : Balanced l (1, 0) 1 := by
  intro b
  congr 1
  apply Prod.ext <;> simp [rightProd, topProd, bottomAction]

private noncomputable def pairing (l : Module.Dual ℂ (Rows m k)) :
    Rows m k →ₗ[ℂ] Module.Dual ℂ (Rows m k) :=
  (topProd - topProd.flip).compr₂ l

private lemma balanced_iff (l : Module.Dual ℂ (Rows m k)) (z : Rows m k) (d : Sq k) :
    Balanced l z d ↔ pairing l z = bottomAction.compr₂ l d := by
  have calc_eq (b : Rows m k) : pairing l z b = l (topProd z b) - l (topProd b z) := by
    change l (topProd z b - topProd b z) = _
    rw [map_sub]
  constructor
  · intro h
    apply LinearMap.ext
    intro b
    change pairing l z b = l (bottomAction d b)
    rw [calc_eq, sub_eq_iff_eq_add, add_comm, ← map_add]
    exact h b
  · intro h b
    have he := LinearMap.congr_fun h b
    change pairing l z b = l (bottomAction d b) at he
    rw [calc_eq, sub_eq_iff_eq_add, add_comm, ← map_add] at he
    exact he

private lemma dvd_of_injective (l : Module.Dual ℂ (Rows m k))
    (hinj : Function.Injective (pairing l)) : k ∣ m := by
  let L := (pairing l).linearEquivOfInjective hinj Subspace.dual_finrank_eq.symm
  let Z := L.symm.toLinearMap.comp (bottomAction.compr₂ l)
  have hZ (d : Sq k) : Balanced l (Z d) d := by
    apply (balanced_iff ..).2
    exact L.apply_symm_apply _
  have uniq {z : Rows m k} {d : Sq k} (hz : Balanced l z d) : Z d = z :=
    hinj (((balanced_iff ..).1 (hZ d)).trans ((balanced_iff ..).1 hz).symm)
  let F : Sq k →ₗ[ℂ] Sq m := (LinearMap.fst ℂ _ _).comp Z
  apply dimension_dvd F
  · exact congrArg Prod.fst (uniq (unit_balanced l))
  · intro d e
    have hh := uniq (product_balanced l (hZ d) (hZ e))
    simpa [F, rightProd, topProd, bottomAction] using congrArg Prod.fst hh

end FrobeniusRows

open FrobeniusRows

theorem OMA.solution : type_of% @OMA.S_mo_208316.main := by
  intro n k hk hdiv A l
  by_contra h
  apply hdiv
  have hinj : Function.Injective (pairing l) := by
    apply (injective_iff_map_eq_zero _).2
    intro a ha
    by_contra hn
    apply h
    refine ⟨a, hn, fun b => ?_⟩
    exact LinearMap.congr_fun ha b
  have hm := dvd_of_injective l hinj
  simpa only [Nat.sub_add_cancel hk] using dvd_add hm (dvd_refl k)
