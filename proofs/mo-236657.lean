import OMAStatements.S_mo_236657
open Finset
open scoped Classical
namespace DegreeSelection

variable {X : Type*} [Fintype X]
private noncomputable def cnt (G : SimpleGraph X) (S : Finset X) (a : X) : ℕ :=
  (S.filter (G.Adj a)).card

private noncomputable def wt (G : SimpleGraph X) (S : Finset X) (a : X) : ℝ :=
  1 / ((cnt G S a : ℝ) + 1)

private noncomputable def harmonic : ℕ → ℝ
  | 0 => 0
  | k+1 => harmonic k + 1/((k:ℝ)+1)

private noncomputable def gain (G : SimpleGraph X) (A S : Finset X) : ℝ :=
  ∑ a ∈ A, harmonic (cnt G S a)

private noncomputable def toVertex (G : SimpleGraph X) (A : Finset X) (f : X → ℝ) (u : X) : ℝ :=
  ∑ a ∈ A, if G.Adj a u then f a else 0

private lemma countInsert (G : SimpleGraph X) (S : Finset X) {u : X} (hu : u ∉ S) (a : X) :
    cnt G (insert u S) a = if G.Adj a u then cnt G S a + 1 else cnt G S a := by
  by_cases e : G.Adj a u <;> simp [cnt,Finset.filter_insert,e,hu]

private lemma gainInsert (G : SimpleGraph X) (A S : Finset X) {u : X} (hu : u ∉ S) :
    gain G A (insert u S) = gain G A S + toVertex G A (wt G S) u := by
  unfold gain toVertex
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [countInsert G S hu]
  by_cases e : G.Adj a u <;> simp [e,harmonic,wt]

private lemma chargeErase (G : SimpleGraph X) (A S : Finset X) {u : X} (hu : u ∈ S) :
    toVertex G A (wt G (S.erase u)) u ≤ 2 * toVertex G A (wt G S) u := by
  unfold toVertex
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  by_cases e : G.Adj a u
  · simp only [if_pos e]
    have hc := countInsert G (S.erase u) (notMem_erase u S) a
    rw [insert_erase hu,if_pos e] at hc
    unfold wt
    rw [hc,Nat.cast_add,Nat.cast_one]
    have h : (0:ℝ) ≤ cnt G (S.erase u) a := Nat.cast_nonneg _
    field_simp
    linarith
  · simp [e]

private lemma select (G : SimpleGraph X) (A : Finset X) : ∃ S : Finset X,
    A ⊆ S ∧ (∀ u ∉ S, toVertex G A (wt G S) u ≤ 1) ∧
      ∀ u ∈ S, u ∉ A → 1 ≤ 2 * toVertex G A (wt G S) u := by
  let sets := univ.filter (fun S : Finset X => A ⊆ S)
  obtain ⟨S,hm,hs⟩ := exists_max_image sets (fun S => gain G A S - (S.card : ℝ))
    (show sets.Nonempty from ⟨A,by simp [sets]⟩)
  have hA := (mem_filter.mp hm).2
  refine ⟨S,hA,?_,?_⟩
  · intro u hu
    have hi := hs (insert u S) (mem_filter.mpr ⟨mem_univ _,hA.trans (subset_insert _ _)⟩)
    rw [gainInsert G A S hu,card_insert_of_notMem hu,Nat.cast_add,Nat.cast_one] at hi
    linarith
  · intro u hu hnot
    have he : A ⊆ S.erase u := fun a ha => mem_erase.mpr ⟨fun h => hnot (h ▸ ha),hA ha⟩
    have hi := hs (S.erase u) (mem_filter.mpr ⟨mem_univ _,he⟩)
    have hg := gainInsert G A (S.erase u) (notMem_erase u S)
    rw [insert_erase hu] at hg
    have hk : ((S.erase u).card : ℝ) + 1 = S.card := by exact_mod_cast card_erase_add_one hu
    linarith [chargeErase G A S hu]

private lemma doubleCount (G : SimpleGraph X) (A B : Finset X) (f : X → ℝ) :
    ∑ u ∈ B, toVertex G A f u = ∑ a ∈ A, (cnt G B a : ℝ) * f a := by
  unfold toVertex
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_filter]
  simp [cnt]

private lemma cnt_mono (G : SimpleGraph X) {S T : Finset X} (h : S ⊆ T) (a : X) :
    cnt G S a ≤ cnt G T a := card_le_card (filter_subset_filter _ h)

private lemma wt_nonneg (G : SimpleGraph X) (S : Finset X) (a : X) : 0 ≤ wt G S a := by
  unfold wt
  positivity

private lemma unitCharge (G : SimpleGraph X) (S : Finset X) (a : X) :
    (cnt G S a : ℝ) * wt G S a ≤ 1 := by
  unfold wt
  rw [mul_one_div,div_le_one (by positivity)]
  linarith

private lemma fullCharge (G : SimpleGraph X) (A S : Finset X)
    (hout : ∀ u ∉ S, toVertex G A (wt G S) u ≤ 1) :
    ∑ a ∈ A, (cnt G univ a : ℝ) * wt G S a ≤ 2 * Fintype.card X := by
  rw [← doubleCount]
  have h1 : ∑ u ∈ S, toVertex G A (wt G S) u ≤ A.card := by
    rw [doubleCount]
    calc
      _ ≤ ∑ _a ∈ A, (1:ℝ) := sum_le_sum fun a _ => unitCharge G S a
      _ = _ := by simp
  have h2 : ∑ u ∈ univ \ S, toVertex G A (wt G S) u ≤ Fintype.card X := by
    calc
      _ ≤ ∑ _u ∈ univ \ S, (1:ℝ) := sum_le_sum fun u hu => hout u (mem_sdiff.mp hu).2
      _ = ((univ \ S).card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast card_le_univ _
  have h3 := sum_sdiff (f := toVertex G A (wt G S)) (subset_univ S)
  have h4 : (A.card : ℝ) ≤ Fintype.card X := by exact_mod_cast card_le_univ A
  linarith

private lemma toVertex_eq (G : SimpleGraph X) (A : Finset X) (f : X → ℝ) (u : X) :
    toVertex G A f u = ∑ a ∈ A.filter (G.Adj u), f a := by
  rw [sum_filter]
  apply sum_congr rfl
  intro a _
  rw [G.adj_comm a u]

private lemma optionalBound (G : SimpleGraph X) {A S : Finset X} (hA : A ⊆ S)
    {D : ℝ} {u : X} (hc : (cnt G S u : ℝ) ≤ D)
    (hu : 1 ≤ 2 * toVertex G A (wt G S) u) :
    1 ≤ 4*D*toVertex G A (fun a => wt G S a ^ 2) u := by
  rw [toVertex_eq] at hu ⊢
  let N := A.filter (G.Adj u)
  have hn : (N.card : ℝ) ≤ D := le_trans (by exact_mod_cast cnt_mono G hA u) hc
  have hcs : (∑ a ∈ N, wt G S a)^2 ≤ (N.card : ℝ) * ∑ a ∈ N, wt G S a ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hs : 0 ≤ ∑ a ∈ N, wt G S a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hfinal := hcs.trans (mul_le_mul_of_nonneg_right hn hs)
  change 1 ≤ 2 * ∑ a ∈ N, wt G S a at hu
  change 1 ≤ 4*D*∑ a ∈ N, wt G S a ^ 2
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 2 * (∑ a ∈ N, wt G S a) + 1 by linarith)]

private lemma countLow (G : SimpleGraph X) (A S : Finset X) (hA : A ⊆ S)
    (hin : ∀ u ∈ S, u ∉ A → 1 ≤ 2 * toVertex G A (wt G S) u)
    (D : ℝ) (hD : 1 ≤ D) :
    ((S.filter fun v => (cnt G S v : ℝ) ≤ D).card : ℝ) ≤
      6*D*∑ a ∈ A, wt G S a := by
  let L := S.filter fun v => (cnt G S v : ℝ) ≤ D
  let w := wt G S
  have hLS : L ⊆ S := filter_subset _ _
  have hw (a : X) : 0 ≤ w a := wt_nonneg G S a
  have hrow (u : X) (hu : u ∈ L) :
      1 ≤ 2*D*(if u ∈ A then w u else 0) + 4*D*toVertex G A (fun a => w a ^ 2) u := by
    have hdeg := (mem_filter.mp hu).2
    by_cases h : u ∈ A
    · rw [if_pos h]
      have hforced : 1 ≤ 2*D*w u := by
        change 1 ≤ 2*D*(1 / ((cnt G S u:ℝ)+1))
        rw [mul_one_div,le_div_iff₀ (by positivity)]
        linarith
      have hz : 0 ≤ toVertex G A (fun a => w a ^ 2) u := by
        rw [toVertex_eq]
        exact sum_nonneg fun _ _ => sq_nonneg _
      linarith [mul_nonneg (show 0 ≤ 4*D by linarith) hz]
    · rw [if_neg h,mul_zero,zero_add]
      exact optionalBound G hA hdeg (hin u (hLS hu) h)
  have hdiag : (∑ u ∈ L, if u ∈ A then w u else 0) ≤ ∑ a ∈ A, w a := by
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg (fun u hu => (mem_filter.mp hu).2)
    exact fun a _ _ => hw a
  have hcol : (∑ u ∈ L, toVertex G A (fun a => w a^2) u) ≤ ∑ a ∈ A, w a := by
    rw [doubleCount]
    apply sum_le_sum
    intro a _
    have hc : (cnt G L a : ℝ) ≤ cnt G S a := by exact_mod_cast cnt_mono G hLS a
    have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg (w a))
    have hunit := mul_le_mul_of_nonneg_right (unitCharge G S a) (hw a)
    change (cnt G S a : ℝ) * w a * w a ≤ 1 * w a at hunit
    nlinarith
  have hsum := sum_le_sum hrow
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hsum
  simp only [sum_const,nsmul_eq_mul,mul_one] at hsum
  change (L.card : ℝ) ≤ _
  linarith [mul_le_mul_of_nonneg_left hdiag (show 0 ≤ 2*D by linarith),
    mul_le_mul_of_nonneg_left hcol (show 0 ≤ 4*D by linarith)]

private lemma regularSet (G : SimpleGraph X) (K : ℝ) (hK : 0 < K) :
    ∃ S : Finset X, (∀ v, K ≤ cnt G univ v → v ∈ S) ∧
      ∀ D : ℝ, 1 ≤ D → ((S.filter fun v => (cnt G S v:ℝ) ≤ D).card:ℝ) * K ≤
        12 * D * Fintype.card X := by
  let A := univ.filter fun a => K ≤ (cnt G univ a:ℝ)
  obtain ⟨S,hA,ho,hi⟩ := select G A
  refine ⟨S,fun v hv => hA (mem_filter.mpr ⟨mem_univ _,hv⟩),?_⟩
  intro D hD
  have hbound : K * ∑ a ∈ A, wt G S a ≤ 2 * Fintype.card X := by
    rw [mul_sum]
    exact le_trans (sum_le_sum (fun a ha => mul_le_mul_of_nonneg_right (mem_filter.mp ha).2
      (wt_nonneg G S a))) (fullCharge G A S ho)
  have h := mul_le_mul_of_nonneg_right (countLow G A S hA hi D hD) hK.le
  have h' := mul_le_mul_of_nonneg_left hbound (show 0 ≤ 6*D by linarith)
  linarith only [h,h']

private lemma fullCnt (G : SimpleGraph X) (v : X) : cnt G univ v = (G.neighborSet v).ncard := by
  unfold cnt
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [SimpleGraph.neighborSet]

private lemma fullDegree (G : SimpleGraph X) (v : X) :
    G.degree v = (G.neighborSet v).ncard := by
  calc
    _ = (G.neighborFinset v).card := rfl
    _ = (G.neighborFinset v : Set X).ncard := (Set.ncard_coe_finset _).symm
    _ = _ := congrArg Set.ncard (G.coe_neighborFinset v)

private lemma scale (n : ℕ) (hn : 2 ≤ n) (t d s : ℝ) :
    12*(2:ℝ)^(t-s)*(2*(2:ℝ)^n) ≤
      (2:ℝ)^((n:ℝ)-s+(d+5)*Real.logb 2 n)*(2:ℝ)^(t-d*Real.logb 2 n) := by
  have hl : 1 ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have htwo : (0:ℝ)<2 := by norm_num
  calc
    _ ≤ (2:ℝ)^(5:ℝ)*(2:ℝ)^(t-s)*(2:ℝ)^(n:ℝ) := by
      rw [Real.rpow_natCast]
      have hh : (2:ℝ)^(5:ℝ)=32 := by norm_num
      rw [hh]
      nlinarith [mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (t-s))
        (pow_nonneg (by norm_num : (0:ℝ)≤2) n)]
    _ ≤ _ := by
      repeat rw [← Real.rpow_add htwo]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end DegreeSelection

open DegreeSelection in
theorem OMA.solution : type_of% @OMA.S_mo_236657.main := by
  intro d hd
  refine ⟨d+5,?_⟩
  intro C hC n hn t G hl hr hmax hdense
  have htwo : (0:ℝ) < 2 := by norm_num
  have hn2 : 2 ≤ n := by
    by_contra h
    have hn1 : n = 1 := by omega
    subst n
    let M := (2:ℝ)^t
    have hdeg (v) : (G.degree v : ℝ) ≤ M := (fullDegree G v) ▸ hmax v
    have hsum := Finset.sum_le_sum (s := univ) (fun v _ => hdeg v)
    rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges] at hsum
    rw [← G.coe_edgeFinset,Set.ncard_coe_finset] at hdense
    simp [Real.rpow_add htwo] at hdense
    norm_num [Fintype.card_sum] at hsum
    dsimp [M] at hsum
    linarith
  let K := (2:ℝ)^(t-d*Real.logb 2 n)
  have hK : 0 < K := Real.rpow_pos_of_pos htwo _
  obtain ⟨S,hh,hbound⟩ := regularSet G K hK
  let H := (⊤ : G.Subgraph).induce (S : Set _)
  refine ⟨H,fun v hv => hh v (by simpa only [fullCnt] using hv),?_⟩
  intro s hs
  let D := (2:ℝ)^(t-s)
  have hD : 1 ≤ D := Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hs.le)
  have he (v) (hv : v ∈ S) : {w | H.Adj v w} = (S.filter (G.Adj v) : Set _) := by
    ext w
    simp [H,SimpleGraph.Subgraph.induce_adj,hv]
  have heq : {v | v ∈ H.verts ∧ (Set.ncard {w | H.Adj v w} : ℝ) ≤ D} =
      (S.filter (fun v => (cnt G S v : ℝ) ≤ D) : Set _) := by
    ext v
    by_cases hv : v ∈ S
    · change (v ∈ S ∧ (Set.ncard {w | H.Adj v w} : ℝ) ≤ D) ↔
          v ∈ S.filter (fun v => (cnt G S v : ℝ) ≤ D)
      rw [he v hv, Set.ncard_coe_finset,mem_filter]
      rfl
    · simp [H,hv]
  change (Set.ncard {v | v ∈ H.verts ∧ (Set.ncard {w | H.Adj v w} : ℝ) ≤ D} : ℝ) ≤ _
  rw [heq,Set.ncard_coe_finset]
  apply (mul_le_mul_iff_left₀ hK).mp
  apply (hbound D hD).trans
  simpa [D,K,Fintype.card_sum,two_mul] using scale n hn2 t d s
