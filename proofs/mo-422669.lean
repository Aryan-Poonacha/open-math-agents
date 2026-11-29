import OMAStatements.S_mo_422669

open scoped Manifold ContDiff
open Set OMA.S_mo_422669

namespace OMA.S_mo_422669.Proof

noncomputable def K (n : ℕ) : Subgroup (Circle × Circle) := (powMonoidHom n : Circle →* Circle).graph

theorem closedK (n : ℕ) : IsClosed (K n : Set (Circle × Circle)) :=
  isClosed_eq (continuous_fst.pow n) continuous_snd

theorem torusK (n : ℕ) : Cotoral ⊥ (K n) := by
  let q : K n →* (Fin 1 → Circle) :=
    MonoidHom.pi (fun _ ↦ (MonoidHom.fst Circle Circle).comp (K n).subtype)
  refine ⟨bot_le,1,q,?_,?_,?_⟩
  · exact continuous_pi (fun _ ↦ continuous_fst.comp continuous_subtype_val)
  · intro f
    refine ⟨⟨(f 0,(f 0)^n),rfl⟩,?_⟩
    funext i
    exact congrArg f (Subsingleton.elim _ _)
  · intro x
    obtain ⟨⟨z,w⟩,h⟩ := x
    change z^n = w at h
    rw [Subgroup.mem_bot]
    constructor
    · intro eq
      have hz : z = 1 := congrFun eq 0
      simp [← h,hz]
    · intro eq
      have hz : z = 1 := congrArg Prod.fst eq
      funext i; exact hz

theorem distinctK : Function.Injective K := by
  intro n m h
  let t : ℝ := Real.pi / (n+m+1)
  have ht : 0 < t := by dsimp [t]; positivity
  have upper : ((n:ℝ)+(m:ℝ)+1)*t = Real.pi := by
    dsimp [t]; field_simp
  have interval (i : ℕ) (hi : i ≤ n+m) : (i:ℝ)*t ∈ Icc 0 Real.pi := by
    have h' : (i:ℝ) ≤ n+m := by exact_mod_cast hi
    exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_right h' ht.le]⟩
  let z := Circle.exp t
  have hx : (z,z^n) ∈ K m := h ▸ (show (z,z^n) ∈ K n from rfl)
  change z^m = z^n at hx
  dsimp [z] at hx
  rw [← Circle.exp_natCast_mul,← Circle.exp_natCast_mul] at hx
  have eq := Circle.exp_injOn_Icc (a := 0) (b := Real.pi) (by linarith [Real.pi_pos])
    (interval m (by omega)) (interval n (by omega)) hx
  exact_mod_cast (mul_right_cancel₀ ht.ne' eq).symm

end OMA.S_mo_422669.Proof

open OMA.S_mo_422669.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422669.main) := by
  intro universal
  obtain ⟨s,hs⟩ := universal _ _ ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ⊥
    (by simp)
  have mem (n : ℕ) : K n ∈ s := by
    obtain ⟨L,hL,g,eq⟩ := hs (K n) (closedK n) (torusK n)
    have same : K n = L := by ext x; simpa [mul_right_comm] using eq x
    rwa [same]
  exact not_injective_infinite_finite (fun n : ℕ ↦ (⟨K n,mem n⟩ : s))
    (fun _ _ h ↦ distinctK (congrArg Subtype.val h))
