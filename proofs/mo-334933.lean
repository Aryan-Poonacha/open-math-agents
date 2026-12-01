import OMAStatements.S_mo_334933

namespace RandomArrangement
open OMA.S_mo_334933 MeasureTheory ProbabilityTheory Set Finset Filter
open scoped Topology
noncomputable section

def signval (P : Prop) : ℝ := by classical exact if P then 1 else 0

theorem count_sides {P N O Z : Prop} (h1 : P ∨ N ↔ O) (h2 : P ∧ N ↔ Z) :
    signval N + signval P = signval O + signval Z := by
  classical
  rw [← h1, ← h2]
  by_cases hp : P <;> by_cases hn : N <;> simp [signval,hp,hn]

theorem open_cell {n m} (W : Mat n m) (b : V n) (s : Fin n → Bool) : IsOpen (cell W b s) := by
  simp only [cell,Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  cases h : s i <;> simp only [side,Bool.false_eq_true,ite_false,ite_true]
  · exact isOpen_lt (by unfold dotProduct; fun_prop) continuous_const
  · exact isOpen_lt continuous_const (by unfold dotProduct; fun_prop)

theorem convex_cell {n m} (W : Mat n m) (b : V n) (s : Fin n → Bool) : Convex ℝ (cell W b s) := by
  intro x hx y hy a c ha hc hac i
  have e : dotProduct (W i) (a • x + c • y) - b i =
      a*(dotProduct (W i) x-b i)+c*(dotProduct (W i) y-b i) := by
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul]
    simp only [smul_eq_mul]
    linear_combination (b i)*hac
  have h1 := hx i
  have h2 := hy i
  rw [e]
  have combo {p q : ℝ} (hp : 0<p) (hq : 0<q) : 0 < a*p+c*q := by
    rcases eq_or_lt_of_le ha with he|he
    · have h := show c=1 by linarith
      simpa [← he,h] using hq
    · exact add_pos_of_pos_of_nonneg (mul_pos he hp) (mul_nonneg hc hq.le)
  cases h : s i <;> simp only [h,side,Bool.false_eq_true,ite_false,ite_true] at h1 h2 ⊢
  · linarith [combo (neg_pos.mpr h1) (neg_pos.mpr h2)]
  · exact combo h1 h2

theorem dot_cons {m} (a t : ℝ) (r x : V m) :
    dotProduct (Fin.cons a r) (Fin.cons t x) = a*t + dotProduct r x := by
  rw [dotProduct,Fin.sum_univ_succ]; rfl

def restrictW {n m} (u : V (m+1)) (W : Mat n (m+1)) : Mat n m :=
  fun i j => W i j.succ - (W i 0 / u 0)*u j.succ
def restrictB {n m} (u : V (m+1)) (W : Mat n (m+1)) (c : ℝ) (b : V n) : V n :=
  fun i => b i - W i 0/u 0*c

theorem dot_split {m} (u x : V (m+1)) : dotProduct u x =
    u 0*x 0 + dotProduct (Fin.tail u) (Fin.tail x) := Fin.sum_univ_succ _

theorem on_plane {n m} (u : V (m+1)) (W : Mat n (m+1)) (c : ℝ) (b : V n)
    (s : Fin n → Bool) (hu : u 0 ≠ 0) :
    (∃ x ∈ cell W b s, dotProduct u x - c = 0) ↔
      (cell (restrictW u W) (restrictB u W c b) s).Nonempty := by
  have eqn (x : V (m+1)) (hx : dotProduct u x - c = 0) (i : Fin n) :
      dotProduct (W i) x - b i =
        dotProduct (restrictW u W i) (Fin.tail x) - restrictB u W c b i := by
    change _ = dotProduct (Fin.tail (W i) - (W i 0 / u 0) • Fin.tail u) (Fin.tail x) - _
    rw [sub_dotProduct,smul_dotProduct,dot_split (W i) x]
    rw [dot_split] at hx
    dsimp only [restrictB,smul_eq_mul]
    field_simp [hu]
    linear_combination W i 0 * hx
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨Fin.tail x,fun i => (eqn x he i) ▸ hx i⟩
  · rintro ⟨z,hz⟩
    let x : V (m+1) := Fin.cons ((c - dotProduct (Fin.tail u) z) / u 0) z
    have htail : Fin.tail x = z := Fin.tail_cons ..
    have he : dotProduct u x - c = 0 := by
      rw [dot_split,htail]
      change u 0*((c - dotProduct (Fin.tail u) z)/u 0) + _ - c = 0
      field_simp
      ring
    refine ⟨x,fun i => ?_,he⟩
    rw [eqn x he,htail]
    exact hz i

theorem cell_cons {n m} (u : V m) (W : Mat n m) (c : ℝ) (b : V n)
    (s : Fin n → Bool) (a : Bool) :
    (cell (Fin.cons u W) (Fin.cons c b) (Fin.cons a s)).Nonempty ↔
      ∃ x ∈ cell W b s, side a (dotProduct u x-c) := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,fun i => hx i.succ,hx 0⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨x,Fin.forall_fin_succ.2 ⟨h,hx⟩⟩

theorem crosses {n m} (u : V (m+1)) (W : Mat n (m+1)) (c : ℝ) (b : V n)
    (s : Fin n → Bool) (hu : u 0 ≠ 0) (x : V (m+1)) (hx : x ∈ cell W b s)
    (he : dotProduct u x - c = 0) :
    (∃ y ∈ cell W b s, 0 < dotProduct u y-c) ∧ (∃ y ∈ cell W b s, dotProduct u y-c < 0) := by
  let v : V (m+1) := Pi.single 0 (u 0)⁻¹
  let path (t : ℝ) := x + t • v
  have hc : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have hmem : (0:ℝ) ∈ path ⁻¹' cell W b s := by simpa [path] using hx
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.1 ((open_cell W b s).preimage hc) 0 hmem
  have hm (t : ℝ) (h : |t| < r) : path t ∈ cell W b s := hs (by simpa [Real.dist_eq] using h)
  have hval (t : ℝ) : dotProduct u (path t)-c = t := by
    simp [path,v,dotProduct_add,dotProduct_smul,dotProduct_single,hu]
    linarith
  refine ⟨⟨path (r/2), hm _ (by rw [abs_of_pos (by linarith)]; linarith), by rw [hval]; linarith⟩,
    ⟨path (-r/2),hm _ (by rw [abs_of_neg (by linarith)]; linarith),by rw [hval]; linarith⟩⟩

theorem deletion {n m} (u : V (m+1)) (W : Mat n (m+1)) (c : ℝ) (b : V n) (hu : u 0 ≠ 0) :
    regions (Fin.cons u W) (Fin.cons c b) =
      regions W b + regions (restrictW u W) (restrictB u W c b) := by
  classical
  change (∑ s, signval ((cell (Fin.cons u W) (Fin.cons c b) s).Nonempty)) =
    (∑ s, signval ((cell W b s).Nonempty)) +
      ∑ s, signval ((cell (restrictW u W) (restrictB u W c b) s).Nonempty)
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  change signval ((cell _ _ (Fin.cons true s)).Nonempty) + signval ((cell _ _ (Fin.cons false s)).Nonempty) = _
  rw [add_comm,cell_cons,cell_cons,← on_plane u W c b s hu]
  apply count_sides
  · constructor
    · rintro (⟨x,hx,_⟩|⟨x,hx,_⟩) <;> exact ⟨x,hx⟩
    · rintro ⟨x,hx⟩
      rcases lt_trichotomy 0 (dotProduct u x-c) with h|h|h
      · exact Or.inl ⟨x,hx,h⟩
      · exact Or.inl (crosses u W c b s hu x hx h.symm).1
      · exact Or.inr ⟨x,hx,h⟩
  · constructor
    · rintro ⟨⟨x,hx,hp⟩,y,hy,hn⟩
      exact (convex_cell W b s).isPreconnected.intermediate_value hy hx
        (f := fun z => dotProduct u z - c) (by unfold dotProduct; fun_prop)
        ⟨le_of_lt (show dotProduct u y-c < 0 from hn), le_of_lt (show 0<dotProduct u x-c from hp)⟩
    · rintro ⟨x,hx,he⟩
      exact crosses u W c b s hu x hx he

def binom (n m : ℕ) : ℝ := ∑ j ∈ range (m+1), (n.choose j : ℝ)
def correction (z m : ℕ) : ℝ := if z=0 then 0 else ((z-1).choose m : ℝ)
def total (n m z : ℕ) := binom n m - correction z m

theorem binom_pascal (n m : ℕ) : binom (n+1) (m+1) = binom n (m+1) + binom n m := by
  unfold binom
  rw [Finset.sum_range_succ' (f := fun j => ((n+1).choose j : ℝ)),
    Finset.sum_range_succ' (f := fun j => (n.choose j : ℝ)) (n := m+1)]
  simp only [Nat.choose_succ_succ',Nat.cast_add,Finset.sum_add_distrib,Nat.choose_zero_right,Nat.cast_one]
  ring

theorem zero_cons {n} (c : ℝ) (b : V n) :
    zeros (Fin.cons c b) = (if c=0 then 1 else 0) + zeros b := by
  unfold zeros
  rw [Fin.sum_univ_succ]
  rfl
theorem zeros_iff {n} (b : V n) : zeros b = 0 ↔ ∀ i, b i ≠ 0 := by
  simp [zeros]

theorem total_add (n m z : ℕ) (c : ℝ) :
    total n (m+1) z + total n m (if c=0 then z else 0) =
      total (n+1) (m+1) ((if c=0 then 1 else 0)+z) := by
  rw [total,total,total,binom_pascal]
  by_cases hc : c=0
  · cases z with
    | zero => simp [hc,correction]
    | succ z =>
      simp [hc,correction,Nat.choose_succ_succ']
      ring
  · simp [hc,correction]
    ring

theorem regions_no_rows {m} (W : Mat 0 m) (b : V 0) : regions W b = total 0 m (zeros b) := by
  classical
  have h (s : Fin 0 → Bool) : (cell W b s).Nonempty := ⟨0,fun i => i.elim0⟩
  simp [regions,h,total,zeros,correction,binom,Finset.sum_range_succ',Nat.choose_zero_succ]

theorem regions_no_cols {n} (W : Mat n 0) (b : V n) : regions W b = total n 0 (zeros b) := by
  classical
  let s0 : Fin n → Bool := fun i => decide (0 < -b i)
  have hh (s : Fin n → Bool) : (cell W b s).Nonempty ↔ (∀ i, b i ≠ 0) ∧ s = s0 := by
    constructor
    · rintro ⟨x,hx⟩
      have he (i : Fin n) := hx i
      simp only [dotProduct,Finset.univ_eq_empty,Finset.sum_empty,zero_sub] at he
      constructor
      · intro i hi
        have hi' := he i
        cases h : s i <;> simp [side,h,hi] at hi'
      · funext i
        have hi := he i
        cases h : s i <;> simp [h,side,s0] at hi ⊢ <;> linarith
    · rintro ⟨hb,rfl⟩
      refine ⟨0,fun i => ?_⟩
      change side (decide (0 < -b i)) (dotProduct (W i) (0 : V 0) - b i)
      rw [dotProduct_zero,zero_sub]
      by_cases h : 0 < -b i
      · simpa only [decide_eq_true h,side,ite_true] using h
      · have hl : -b i < 0 := by have := hb i; grind
        simpa only [decide_eq_false h,side,Bool.false_eq_true,ite_false] using hl
  by_cases hb : ∀ i, b i ≠ 0
  · simp [regions,hh,hb,total,binom,correction,(zeros_iff b).2 hb]
  · have hz := mt (zeros_iff b).1 hb
    simp [regions,hh,hb,total,binom,correction,hz]

theorem measurable_regions {n m} (b : V n) (M : Mat n m) : Measurable (fun W => regions (W+M) b) := by
  classical
  unfold regions
  refine Finset.measurable_fun_sum _ fun s _ => Measurable.ite ?_ measurable_const measurable_const
  apply IsOpen.measurableSet
  change IsOpen {W : Mat n m | ∃ x : V m, ∀ i, side (s i) (dotProduct ((W+M) i) x-b i)}
  simp only [Set.ofPred_exists,Set.ofPred_forall]
  refine isOpen_iUnion fun x => isOpen_iInter_of_finite fun i => ?_
  cases hs : s i <;> simp only [side,Bool.false_eq_true,ite_false,ite_true]
  · apply isOpen_lt _ continuous_const
    simp only [Pi.add_apply,dotProduct]
    fun_prop
  · apply isOpen_lt continuous_const
    simp only [Pi.add_apply,dotProduct]
    fun_prop

def γ : Measure ℝ := gaussianReal 0 1
def vecLaw (n : ℕ) : Measure (V n) := Measure.pi fun _ => γ
instance : IsProbabilityMeasure γ := by unfold γ; infer_instance
instance : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
instance (n : ℕ) : IsProbabilityMeasure (vecLaw n) := by unfold vecLaw; infer_instance
instance (n m : ℕ) : IsProbabilityMeasure (law n m) := by unfold law; infer_instance

theorem mp_cons {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] (n : ℕ) :
    MeasurePreserving (fun p : α × (Fin n → α) => Fin.cons p.1 p.2)
      (μ.prod (Measure.pi fun _ => μ)) (Measure.pi fun _ => μ) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,cast_eq] using h

theorem ae_assembly {α β δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {ξ : Measure δ} {f : α × β → δ}
    (hf : MeasurePreserving f (μ.prod ν) ξ) {P : δ → Prop}
    (hp : MeasurableSet {w | P w}) :
    (∀ᵐ w ∂ξ, P w) ↔ ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, P (f (x,y)) := by
  rw [← hf.map_eq, ae_map_iff hf.measurable.aemeasurable hp]
  exact Measure.ae_prod_iff_ae_ae (p := fun z => P (f z)) (hf.measurable hp)

theorem split_rows {n m} {P : Mat (n+1) m → Prop} (hp : MeasurableSet {W | P W}) :
    (∀ᵐ W ∂law (n+1) m, P W) ↔ ∀ᵐ u ∂vecLaw m, ∀ᵐ W ∂law n m, P (Fin.cons u W) :=
  ae_assembly (mp_cons (vecLaw m) n) hp

def joinCols {n m} (v : V n) (M : Mat n m) : Mat n (m+1) := fun i => Fin.cons (v i) (M i)

theorem mp_cols (n m : ℕ) : MeasurePreserving (fun p : V n × Mat n m => joinCols p.1 p.2)
    ((vecLaw n).prod (law n m)) (law n (m+1)) := by
  have h := (measurePreserving_arrowProdEquivProdArrow ℝ (V m) (Fin n)
    (fun _ => γ) (fun _ => vecLaw m)).symm
  exact (measurePreserving_pi (fun _ : Fin n => γ.prod (vecLaw m))
    (fun _ => vecLaw (m+1)) (fun _ => mp_cons γ m)).comp h

theorem split_cols {n m} {P : Mat n (m+1) → Prop} (hp : MeasurableSet {W | P W}) :
    (∀ᵐ W ∂law n (m+1), P W) ↔ ∀ᵐ v ∂vecLaw n, ∀ᵐ M ∂law n m, P (joinCols v M) :=
  ae_assembly (mp_cols n m) hp

theorem avoid_coord {n} (i : Fin n) (t : ℝ) : ∀ᵐ x ∂vecLaw n, x i ≠ t :=
  (measurePreserving_eval (fun _ : Fin n => γ) i).quasiMeasurePreserving.ae (γ.ae_ne t)

theorem region_event {n m} (b : V n) (M : Mat n m) (t : ℝ) :
    MeasurableSet {W | regions (W+M) b = t} :=
  measurableSet_eq_fun (measurable_regions b M) measurable_const

set_option maxHeartbeats 400000 in
theorem almost_sure (n : ℕ) : ∀ m (b : V n) (M : Mat n m),
    ∀ᵐ W ∂law n m, regions (W+M) b = total n m (zeros b) := by
  induction n with
  | zero => exact fun m b M => .of_forall fun W => regions_no_rows (W+M) b
  | succ n ih =>
    intro m b M
    cases m with
    | zero => exact .of_forall fun W => regions_no_cols (W+M) b
    | succ m =>
      let c := b 0
      let B := Fin.tail b
      let D := Fin.tail M
      have hb : Fin.cons c B = b := Fin.cons_self_tail b
      have hfull := region_event b M (total (n+1) (m+1) (zeros b))
      apply (split_rows hfull).2
      filter_upwards [avoid_coord 0 (-(M 0 0))] with row hrow
      let u := row + M 0
      have hu : u 0 ≠ 0 := by change row 0 + M 0 0 ≠ 0; exact fun h => hrow (by linarith)
      have hcons : Measurable (fun N : Mat n (m+1) => (Fin.cons row N : Mat (n+1) (m+1))) :=
        (mp_cons (vecLaw (m+1)) n).measurable.comp ((measurable_const (a := row)).prodMk measurable_id)
      apply (split_cols (hcons hfull)).2
      have hdel := (split_cols (region_event B D (total n (m+1) (zeros B)))).1 (ih _ B D)
      have hav : ∀ᵐ v ∂vecLaw n, ∀ i, v i ≠ B i*u 0/c-D i 0 :=
        ae_all_iff.2 (fun i => avoid_coord i _)
      filter_upwards [hdel,hav] with v hv havoid
      let S : Mat n m := fun i j => D i j.succ - (v i + D i 0)/u 0*u j.succ
      let b' : V n := fun i => B i - (v i + D i 0)/u 0*c
      have hzero : zeros b' = if c=0 then zeros B else 0 := by
        by_cases hc : c=0
        · simp [b',hc]
        · rw [if_neg hc,zeros_iff]
          intro i h
          apply havoid i
          change B i - (v i + D i 0)/u 0*c = 0 at h
          field_simp [hu] at h
          field_simp [hc]
          linarith
      filter_upwards [hv, ih m b' S] with T h1 h2
      let W := joinCols v T + D
      have hW : Fin.cons row (joinCols v T) + M = Fin.cons u W := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      have hS : restrictW u W = T+S := by
        funext i j
        change T i j + D i j.succ - (v i + D i 0)/u 0*u j.succ = T i j + _
        dsimp only [S]
        ring
      have hb' : restrictB u W c B = b' := rfl
      rw [hW,← hb,deletion u W c B hu,hS,hb',h2,hzero,zero_cons]
      have hd : regions W B = total n (m+1) (zeros B) := h1
      rw [hd,total_add]

end
end RandomArrangement

open OMA.S_mo_334933 RandomArrangement MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_334933.main := by
  intro n m b
  have h := almost_sure n m b 0
  simp only [add_zero] at h
  exact (integral_congr_ae h).trans (by simp [total,binom,correction])
