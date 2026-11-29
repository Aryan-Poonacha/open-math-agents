import OMAStatements.S_mo_209676

open Finset

namespace OMA.S_mo_209676.Proof

-- If every vertex has a successor, following successors produces a closed walk.
theorem sink {I : Type*} (R : Finset I) (hr : R.Nonempty) (E : I → I → Prop)
    (closed : ∀ (k : ℕ), 0 < k → ∀ s : ℕ → I, s k = s 0 →
      (∀ j < k, E (s j) (s (j+1))) → False) :
    ∃ i ∈ R, ∀ j ∈ R, ¬ E i j := by
  classical
  by_contra! bad
  have step (x : R) : ∃ j : R, E x j := by
    obtain ⟨j,hj,e⟩ := bad x x.2
    exact ⟨⟨j,hj⟩,e⟩
  choose next edge using step
  obtain ⟨x,hx⟩ := hr
  let u (k : ℕ) := next^[k] (⟨x,hx⟩ : R)
  obtain ⟨b,d,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite u
  wlog hlt : b < d generalizing b d
  · exact this d b hne.symm he.symm (by omega)
  let s (j : ℕ) : I := u (b+j)
  apply closed (d-b) (by omega) s
  · dsimp [s]; rw [show b+(d-b) = d by omega,he]
  · intro j hj
    exact (show E (u (b+j)) (u ((b+j)+1)) from by
      simp only [u,Function.iterate_succ_apply']; exact edge _)

variable {I Y R : Type*} [DecidableEq I] [CommRing R]

def shifted (φ : R →+* Module.End ℝ (Y → ℝ)) (d : I → R) (S : Finset I) :=
  φ (∏ i ∈ S, (1+d i))

theorem shift_mul (φ : R →+* Module.End ℝ (Y → ℝ)) (d : I → R)
    (rule : ∀ i (g h : Y → ℝ), φ (1+d i) (g*h) = φ (1+d i) g * φ (1+d i) h)
    (S : Finset I) (g h : Y → ℝ) :
    shifted φ d S (g*h) = shifted φ d S g * shifted φ d S h := by
  induction S using Finset.induction_on with
  | empty => simp [shifted]
  | insert i S hi ih =>
    simp only [shifted,prod_insert hi,map_mul,Module.End.mul_apply] at *
    rw [ih,rule]

theorem shift_prod {J : Type*} (φ : R →+* Module.End ℝ (Y → ℝ)) (d : I → R)
    (rule : ∀ i (g h : Y → ℝ), φ (1+d i) (g*h) = φ (1+d i) g * φ (1+d i) h)
    (S : Finset I) {K : Finset J} (hk : K.Nonempty) (g : J → Y → ℝ) :
    shifted φ d S (∏ j ∈ K, g j) = ∏ j ∈ K, shifted φ d S (g j) := by
  classical
  induction hk using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons j K hj hn ih => simp only [prod_cons,shift_mul φ d rule,ih]

theorem preserved (K S : Finset I) (sub : S ⊆ K) (ne : S ≠ K)
    (val : Finset I → I → ℝ)
    (extend : ∀ T ⊆ K, T ≠ K → ∃ i ∈ K \ T, ∀ j ∈ K \ T, val (insert i T) j = val T j) :
    ∃ j ∈ K \ S, val S j = val K j := by
  obtain ⟨i,hi,ok⟩ := extend S sub ne
  by_cases e : insert i S = K
  · exact ⟨i,hi,(e ▸ ok i hi).symm⟩
  · obtain ⟨j,hj,h⟩ := preserved K (insert i S) (insert_subset (mem_sdiff.mp hi).1 sub) e val extend
    have hj' : j ∈ K \ S := mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,fun h ↦ (mem_sdiff.mp hj).2 (mem_insert_of_mem h)⟩
    exact ⟨j,hj',(ok j hj').symm.trans h⟩
termination_by (K \ S).card
decreasing_by
  apply card_lt_card
  rw [ssubset_iff_subset_ne]
  refine ⟨?_,?_⟩
  · intro z hz
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun h ↦ (mem_sdiff.mp hz).2 (mem_insert_of_mem h)⟩
  · intro eq
    have h' : i ∈ K \ insert i S := eq.symm ▸ hi
    exact (mem_sdiff.mp h').2 (mem_insert_self ..)

theorem coordinate (φ : R →+* Module.End ℝ (Y → ℝ)) (d : I → R)
    (rule : ∀ i (g h : Y → ℝ), φ (1+d i) (g*h) = φ (1+d i) g * φ (1+d i) h)
    (f : I → Y → ℝ)
    (cyc : ∀ (m : ℕ), 0 < m → ∀ s : ℕ → I, s m = s 0 →
      (∏ k ∈ range m, φ (d (s k)) (f (s (k+1)))) = 0)
    (K : Finset I) (hn : K.Nonempty) (S : Finset I) (sub : S ⊆ K) (y : Y) :
    ∃ j ∈ K, shifted φ d S (f j) y = shifted φ d K (f j) y := by
  by_cases e : S = K
  · obtain ⟨j,hj⟩ := hn; exact ⟨j,hj,e ▸ rfl⟩
  let v (T : Finset I) (j : I) := shifted φ d T (f j) y
  suffices h : ∃ j ∈ K \ S, v S j = v K j by
    obtain ⟨j,hj,he⟩ := h; exact ⟨j,(mem_sdiff.mp hj).1,he⟩
  apply preserved K S sub e v
  intro T ht ne
  have left : (K \ T).Nonempty := sdiff_nonempty.mpr (fun h ↦ ne (Subset.antisymm ht h))
  let E (i j : I) := shifted φ d T (φ (d i) (f j)) y ≠ 0
  obtain ⟨i,hi,clean⟩ := sink (K \ T) left E (by
    intro m hm s loop edges
    have h := congrArg (fun g : Y → ℝ ↦ shifted φ d T g y) (cyc m hm s loop)
    simp only [shift_prod φ d rule T (nonempty_range_iff.mpr (by omega : m ≠ 0)),
      prod_apply,map_zero,Pi.zero_apply] at h
    exact (prod_ne_zero_iff.mpr (fun k hk ↦ edges k (mem_range.mp hk))) h)
  refine ⟨i,hi,?_⟩
  intro j hj
  have h := not_not.mp (clean j hj)
  change shifted φ d (insert i T) (f j) y = shifted φ d T (f j) y
  have ni := (mem_sdiff.mp hi).2
  simp only [shifted,prod_insert ni] at *
  rw [mul_comm,map_mul,Module.End.mul_apply,map_add,map_one,LinearMap.add_apply,
    Module.End.one_apply,map_add,Pi.add_apply,h,add_zero]

def alt (K : Finset I) (h : Finset I → ℝ) := ∑ S ∈ K.powerset, (-1 : ℝ)^(K \ S).card * h S

theorem expand (φ : R →+* Module.End ℝ (Y → ℝ)) (d : I → R) (K : Finset I) (g : Y → ℝ) (y : Y) :
    (φ (∏ i ∈ K, d i)) g y = alt K (fun S ↦ shifted φ d S g y) := by
  have sign (k : ℕ) (v : Y → ℝ) : (φ ((-1 : R)^k)) v y = (-1 : ℝ)^k * v y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',map_mul,Module.End.mul_apply,map_neg,map_one,LinearMap.neg_apply,Module.End.one_apply]
      change -((φ ((-1:R)^k)) v y) = _
      rw [ih,pow_succ']; ring
  have e : (∏ i ∈ K, d i) = ∑ S ∈ K.powerset, (-1 : R)^(K \ S).card * ∏ i ∈ S, (1+d i) := by
    simpa [mul_comm] using prod_add (fun i ↦ 1+d i) (fun _ ↦ (-1:R)) K
  simp only [e,map_sum,LinearMap.sum_apply,Finset.sum_apply,alt]
  exact sum_congr rfl (fun S _ ↦ by rw [map_mul,Module.End.mul_apply,sign]; rfl)

theorem mixed (φ : R →+* Module.End ℝ (Y → ℝ)) (d : I → R)
    (rule : ∀ i (g h : Y → ℝ), φ (1+d i) (g*h) = φ (1+d i) g * φ (1+d i) h)
    (f : I → Y → ℝ)
    (cyc : ∀ (m : ℕ), 0 < m → ∀ s : ℕ → I, s m = s 0 →
      (∏ k ∈ range m, φ (d (s k)) (f (s (k+1)))) = 0)
    (K : Finset I) (hn : K.Nonempty) :
    (φ (∏ i ∈ K, d i)) (∏ i ∈ K, f i) = 0 := by
  classical
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    funext y
    let v (S : Finset I) (i : I) := shifted φ d S (f i) y
    let a (J : Finset I) := alt K (fun S ↦ ∏ i ∈ J, v S i)
    have evalJ (J : Finset I) (hj : J.Nonempty) :
        a J = (φ (∏ i ∈ K, d i)) (∏ j ∈ J, f j) y := by
      rw [expand]
      unfold a v
      congr 1
      funext S
      rw [shift_prod φ d rule S hj,prod_apply]
    have minor (J : Finset I) (hJ : J ⊆ K) (ne : J ≠ K) : a J = 0 := by
      rcases J.eq_empty_or_nonempty with rfl|hj
      · have h := prod_add (fun _ : I ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ)) K
        simpa [a,alt,hn.ne_empty,eq_comm] using h
      · rw [evalJ J hj,← prod_sdiff (f := d) hJ,map_mul,Module.End.mul_apply,
          ih J (Finset.ssubset_iff_subset_ne.mpr ⟨hJ,ne⟩) hj,map_zero,Pi.zero_apply]
    let C (J : Finset I) := ∏ i ∈ K \ J, -v K i
    have center (S : Finset I) (hs : S ∈ K.powerset) : ∑ J ∈ K.powerset, (∏ i ∈ J, v S i) * C J = 0 := by
      change (∑ J ∈ K.powerset, (∏ i ∈ J, v S i) * ∏ i ∈ K \ J, -v K i) = 0
      rw [← prod_add,prod_eq_zero_iff]
      obtain ⟨j,hj,eq⟩ := coordinate φ d rule f cyc K hn S (mem_powerset.mp hs) y
      exact ⟨j,hj,by change v S j + -v K j = 0; change v S j = v K j at eq; rw [eq,add_neg_cancel]⟩
    have allzero : (∑ J ∈ K.powerset, a J * C J) = 0 := by
      simp only [a,alt,sum_mul]
      rw [sum_comm]
      apply sum_eq_zero
      intro S hs
      simp only [mul_assoc,← mul_sum,center S hs,mul_zero]
    rw [sum_eq_single K] at allzero
    · simpa [C,evalJ K hn] using allzero
    · intro J hJ ne; rw [minor J (mem_powerset.mp hJ) ne,zero_mul]
    · simp

end OMA.S_mo_209676.Proof

open OMA.S_mo_209676.Proof
open scoped IsMulCommutative

theorem OMA.solution : type_of% @OMA.S_mo_209676.main := by
  intro Y n hn D f _ comm rule cyc
  classical
  let A := Algebra.adjoin ℝ (Set.range D)
  let : IsMulCommutative A := Algebra.isMulCommutative_adjoin ℝ (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact LinearMap.ext (comm i j))
  let d (i : Fin n) : A := ⟨D i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let φ := A.val.toRingHom
  have tr (i : Fin n) (g h : Y → ℝ) : φ (1+d i) (g*h) = φ (1+d i) g * φ (1+d i) h := by
    change g*h + D i (g*h) = (g + D i g) * (h + D i h)
    rw [rule]; ring
  have hn' : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  have h := mixed φ d tr f cyc univ hn'
  have fold (l : List (Fin n)) (g : Y → ℝ) :
      l.foldr (fun i v ↦ D i v) g = φ ((l.map d).prod) g := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih,Module.End.mul_apply,d,φ]
  rw [fold,List.map_ofFn,List.prod_ofFn]
  exact h
