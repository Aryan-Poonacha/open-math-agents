import OMAStatements.S_mo_1266

open OMA.S_mo_1266 Filter
open scoped Topology

private def ar {C : Type} : Bool ⊕ C → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

private abbrev Chain (C : Type) :=
  {s : ℕ → Bool ⊕ C // ∀ n c, s n = .inr c → s (n+1) = .inr c}

private theorem read_zero {C : Type} (t : Trees (@ar C)) (pre v : List ℕ) :
    t.val (pre ++ v) = t.val (pre ++ List.replicate (v.count 0) 0) := by
  induction v generalizing pre with
  | nil => simp
  | cons j v ih =>
    by_cases hj : j = 0
    · subst j
      have H := ih (pre ++ [0])
      rw [List.append_assoc, List.append_assoc] at H
      simpa [List.replicate_succ, List.count_cons] using H
    · rw [t.property pre j v (by cases h : t.val pre <;> simp [ar]; omega)]
      simpa [List.count_cons, hj] using ih pre

private def readChain {C : Type} (t : Trees (@ar C)) : Chain C :=
  ⟨fun n => t.val (List.replicate n 0), by
    intro n c hc
    have h := t.property (List.replicate n 0) 0 [] (by simp [hc, ar])
    simpa [List.replicate_succ'] using h.trans (by simpa using hc)⟩

private theorem sticky {C : Type} (s : Chain C) {n : ℕ} {c : C} (h : s.val n = .inr c) (k : ℕ) :
    s.val (n+k) = .inr c := by
  induction k with
  | zero => simpa using h
  | succ k ih => exact s.property (n+k) c ih

private def makeTree {C : Type} (s : Chain C) : Trees (@ar C) :=
  ⟨fun v => s.val (v.count 0), by
    intro u j v hj
    simp only [List.count_append, List.count_cons]
    split
    · rename_i he
      have hz : j = 0 := by simpa using he
      subst j
      cases h : s.val (u.count 0) with
      | inl b => simp [h, ar] at hj
      | inr c =>
        dsimp at hj
        convert (sticky s h ((v.count 0)+1)).trans (sticky s h (v.count 0)).symm using 1
    · rfl⟩

private def treeChain (C : Type) [TopologicalSpace C] : Trees (@ar C) ≃ₜ Chain C where
  toFun := readChain
  invFun := makeTree
  left_inv t := by
    apply Subtype.ext
    funext v
    exact (by simpa [readChain, makeTree] using (read_zero t [] v).symm)
  right_inv s := by
    apply Subtype.ext
    funext n
    simp [readChain, makeTree]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun n => (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun v => (continuous_apply _).comp continuous_subtype_val


private abbrev Words (C : Type) := (List Bool × C) ⊕ (ℕ → Bool)

private def peek {C : Type} (w : List Bool) (c : C) (k : ℕ) : Bool ⊕ C :=
  match w.reverse[k]? with
  | some b => .inl b
  | none => .inr c

private theorem peek_lt {C : Type} (w : List Bool) (c : C) {k : ℕ} (hk : k < w.length) :
    peek w c k = .inl (w.reverse[k]'(by simpa)) := by
  simp [peek, List.getElem?_eq_getElem (by simpa using hk : k < w.reverse.length)]

private theorem peek_ge {C : Type} (w : List Bool) (c : C) {k : ℕ} (hk : w.length ≤ k) :
    peek w c k = .inr c := by
  have hx : w.reverse[k]? = none := List.getElem?_eq_none (by simpa using hk)
  simp [peek,hx]

private def encode {C : Type} : Words C → Chain C
  | .inl (w,c) => ⟨peek w c, fun n d h => by
      by_cases hn : n < w.length
      · rw [peek_lt w c hn] at h
        contradiction
      · rw [peek_ge w c (by omega)] at h
        exact (peek_ge w c (by omega)).trans h⟩
  | .inr s => ⟨fun n => .inl (s n), by simp⟩

private theorem finite_determined {C : Type} (w : List Bool) (c : C) (y : Words C)
    (h : ∀ k ≤ w.length, (encode y).val k = peek w c k) : y = .inl (w,c) := by
  rcases y with ⟨v,d⟩ | s
  · change ∀ k ≤ w.length, peek v d k = peek w c k at h
    have hlen : v.length = w.length := by
      rcases lt_trichotomy v.length w.length with hv | hv | hv
      · have H := h v.length hv.le
        rw [peek_lt w c hv, peek_ge v d le_rfl] at H
        contradiction
      · exact hv
      · have H := h w.length le_rfl
        rw [peek_lt v d hv, peek_ge w c le_rfl] at H
        contradiction
    have hc := h w.length le_rfl
    rw [peek_ge w c le_rfl, peek_ge v d hlen.le] at hc
    have hv : v.reverse = w.reverse := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi hi'
      have hiw : i < w.length := by simpa using hi'
      have H := h i hiw.le
      rw [peek_lt v d (by omega), peek_lt w c hiw] at H
      exact Sum.inl.inj H
    have := congrArg List.reverse hv
    simp only [List.reverse_reverse] at this
    rw [this, Sum.inr.inj hc]
  · have H := h w.length le_rfl
    rw [peek_ge w c le_rfl] at H
    contradiction

private noncomputable def wordEquiv (C : Type) : Words C ≃ Chain C :=
  Equiv.ofBijective encode (by
    constructor
    · intro x y h
      rcases x with ⟨w,c⟩ | s
      · exact (finite_determined w c y fun k _ => congrArg (fun v : Chain C => v.val k) h.symm).symm
      · rcases y with ⟨v,d⟩ | t
        · exact finite_determined v d (.inr s) fun k _ => congrArg (fun v : Chain C => v.val k) h
        · congr
          funext n
          exact Sum.inl.inj (congrArg (fun v : Chain C => v.val n) h)
    · intro s
      classical
      let bit (n : ℕ) : Bool := (s.val n).elim id (fun _ => false)
      by_cases ht : ∃ n, ∃ c, s.val n = .inr c
      · let n := Nat.find ht
        obtain ⟨c,hc⟩ := Nat.find_spec ht
        change s.val n = .inr c at hc
        let w := (List.ofFn (fun i : Fin n => bit i)).reverse
        have hw : w.length = n := by simp [w]
        refine ⟨.inl (w,c),Subtype.ext (funext fun k => ?_)⟩
        change peek w c k = s.val k
        by_cases hk : k < n
        · rw [peek_lt w c (by omega)]
          have hnone := Nat.find_min ht hk
          cases hz : s.val k with
          | inl b => simp [w, bit, hz]
          | inr d => exact (hnone ⟨d,hz⟩).elim
        · rw [peek_ge w c (by omega)]
          simpa [Nat.add_sub_of_le (show n ≤ k by omega)] using (sticky s hc (k-n)).symm
      · refine ⟨.inr bit,Subtype.ext (funext fun k => ?_)⟩
        change Sum.inl (bit k) = s.val k
        cases hz : s.val k with
        | inl b => simp [bit,hz]
        | inr c => exact (ht ⟨k,c,hz⟩).elim)


private def pack (w : List Bool) (b : Bool) : List Bool :=
  if true ∈ b::w then b::w else w

private def unpack : List Bool → List Bool × Bool
  | [] => ([],false)
  | b::w => if true ∈ b::w then (w,b) else (b::w,false)

private theorem unpack_pack (w : List Bool) (b : Bool) : unpack (pack w b) = (w,b) := by
  by_cases h : true ∈ b::w
  · simp [pack,unpack,h]
  · have hb : b = false := by cases b <;> simp_all
    subst b
    have hn : true ∉ w := by simpa using h
    simp only [pack, if_neg h]
    cases w with
    | nil => rfl
    | cons c w => simp [unpack,hn]

private theorem pack_unpack (w : List Bool) : pack (unpack w).1 (unpack w).2 = w := by
  cases w with
  | nil => rfl
  | cons b w =>
    by_cases h : true ∈ b::w <;> simp [pack,unpack,h]

private def recode : Words Bool ≃ Words Unit where
  toFun
    | .inl (w,b) => .inl (pack w b,())
    | .inr s => .inr s
  invFun
    | .inl (w,_) => .inl (unpack w)
    | .inr s => .inr s
  left_inv := by
    rintro (⟨w,b⟩ | s)
    · exact congrArg Sum.inl (unpack_pack w b)
    · rfl
  right_inv := by
    rintro (⟨w,⟨⟩⟩ | s)
    · exact congrArg (fun l => Sum.inl (l,())) (pack_unpack w)
    · rfl

private theorem peek_cons_lt {C : Type} (w : List Bool) (b : Bool) (c : C) {k : ℕ}
    (hk : k < w.length) :
    peek (b::w) c k = .inl (w.reverse[k]'(by simpa)) := by
  rw [peek_lt _ _ (by simp; omega)]
  simp [List.getElem_append_left, hk]

private theorem keep_pack (w : List Bool) (c : Bool) (k : ℕ) (hk : k+1 < w.length) :
    (encode (recode (.inl (w,c)))).val k = .inl (w.reverse[k]'(by simp; omega)) := by
  change peek (pack w c) () k = _
  unfold pack
  split
  · exact peek_cons_lt _ _ _ (by omega)
  · exact peek_lt _ _ (by omega)

private theorem keep_unpack (w : List Bool) (c : Unit) (k : ℕ) (hk : k+1 < w.length) :
    (encode (recode.symm (.inl (w,c)))).val k = .inl (w.reverse[k]'(by simp; omega)) := by
  cases w with
  | nil => simp at hk
  | cons b w =>
    change peek (unpack (b::w)).1 (unpack (b::w)).2 k = _
    have hkw : k < w.length := by simp at hk; omega
    by_cases h : true ∈ b::w
    · simp only [unpack, if_pos h, peek_lt w b hkw]
      simp [List.getElem_append_left, hkw]
    · simp only [unpack, if_neg h]
      exact peek_lt _ _ (by simp; omega)

private theorem continuous_code {C D : Type} [TopologicalSpace C] [DiscreteTopology C]
    [TopologicalSpace D] [DiscreteTopology D]
    (f : Words C → Words D) (hinf : ∀ s, f (.inr s) = .inr s)
    (hkeep : ∀ (w : List Bool) (c : C) (k : ℕ) (hk : k+1 < w.length),
      (encode (f (.inl (w,c)))).val k = .inl (w.reverse[k]'(by simp; omega))) :
    Continuous (fun x : Chain C => encode (f ((wordEquiv C).symm x))) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  apply continuous_iff_continuousAt.mpr
  intro x
  have ht (n : ℕ) : ∀ᶠ y : Chain C in 𝓝 x, y.val n = x.val n := by
    have hh : Continuous (fun y : Chain C => y.val n) := (continuous_apply n).comp continuous_subtype_val
    simpa only [ContinuousAt, nhds_discrete, tendsto_pure] using hh.continuousAt (x := x)
  have hp (N : ℕ) : ∀ᶠ y : Chain C in 𝓝 x, ∀ n ≤ N, y.val n = x.val n := by
    induction N with
    | zero => simpa using ht 0
    | succ N ih =>
      filter_upwards [ih, ht (N+1)] with y hy hy' n hn
      rcases Nat.le_succ_iff.mp hn with hm | rfl
      · exact hy n hm
      · exact hy'
  rw [ContinuousAt, nhds_discrete (α := Bool ⊕ D), tendsto_pure]
  generalize hx : (wordEquiv C).symm x = X
  have hxe : encode X = x := by rw [← hx]; exact (wordEquiv C).apply_symm_apply x
  rcases X with ⟨w,c⟩ | s
  · filter_upwards [hp w.length] with y hy
    have hh := finite_determined w c ((wordEquiv C).symm y) (by
      intro n hn
      change ((wordEquiv C) ((wordEquiv C).symm y)).val n = (encode (.inl (w,c))).val n
      rw [Equiv.apply_symm_apply, hxe]
      exact hy n hn)
    simp only [hh]
  · filter_upwards [hp (k+1)] with y hy
    let Y := (wordEquiv C).symm y
    have hye : encode Y = y := (wordEquiv C).apply_symm_apply y
    change (encode (f Y)).val k = (encode (f (.inr s))).val k
    rw [hinf]
    rcases hh : Y with ⟨w,c⟩ | t
    · rw [hh] at hye
      have hlen : k+1 < w.length := by
        by_contra! hn
        have he := hy (k+1) le_rfl
        rw [← hye, ← hxe] at he
        change peek w c (k+1) = .inl (s (k+1)) at he
        rw [peek_ge w c hn] at he
        contradiction
      rw [hkeep _ _ _ hlen]
      have he := hy k (by omega)
      rw [← hye, ← hxe] at he
      change peek w c k = _ at he
      rw [peek_lt w c (by omega)] at he
      exact congrArg (@Sum.inl Bool D) (Sum.inl.inj he)
    · rw [hinf]
      have he := hy k (by omega)
      rw [← hye, ← hxe, hh] at he
      exact congrArg (@Sum.inl Bool D) (Sum.inl.inj he)


private noncomputable def chainHomeo : Chain Bool ≃ₜ Chain Unit where
  toEquiv := (wordEquiv Bool).symm.trans (recode.trans (wordEquiv Unit))
  continuous_toFun := continuous_code recode (fun _ => rfl) keep_pack
  continuous_invFun := continuous_code recode.symm (fun _ => rfl) keep_unpack

private theorem valBool (x : ℂ) : value (@ar Bool) x = 2*x+2 := by
  simp [value, Fintype.sum_sum_type, ar]

private theorem valUnit (x : ℂ) : value (@ar Unit) x = 2*x+1 := by
  simp [value, Fintype.sum_sum_type, ar]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_1266.main) := by
  intro h
  have hB : ¬ ∃ k : ℕ, ∀ x : ℂ, value (@ar Bool) x = x+k := by
    rintro ⟨k,hk⟩
    have h0 := hk 0
    have h1 := hk 1
    rw [valBool] at h0 h1
    apply one_ne_zero (α := ℂ)
    linear_combination h1 - h0
  have hU : ¬ ∃ k : ℕ, ∀ x : ℂ, value (@ar Unit) x = x+k := by
    rintro ⟨k,hk⟩
    have h0 := hk 0
    have h1 := hk 1
    rw [valUnit] at h0 h1
    apply one_ne_zero (α := ℂ)
    linear_combination h1 - h0
  obtain ⟨x,hx,hy⟩ := h (Bool ⊕ Bool) (Bool ⊕ Unit) ar ar hB hU
    ⟨((treeChain Bool).trans chainHomeo).trans (treeChain Unit).symm⟩
  rw [valBool] at hx
  rw [valUnit] at hy
  have hz : (1:ℂ) = 0 := by linear_combination hx - hy
  exact one_ne_zero hz
