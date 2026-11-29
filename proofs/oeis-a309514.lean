import OMAStatements.S_oeis_a309514

open OMA.S_oeis_a309514

def takTr (x : Cell 9) : Cell 9 := (x.2, x.1)

def takRf (x : Cell 9) : Cell 9 := (x.1, Fin.rev x.2)

theorem takTr_tr (x : Cell 9) : takTr (takTr x) = x := rfl

theorem takRf_rf (x : Cell 9) : takRf (takRf x) = x := by
  simp [takRf]

theorem takAdj_symm {u v : Cell 9} (h : adjacent u v) : adjacent v u := by
  unfold adjacent at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h1.symm, h2.symm⟩

theorem takAdj_tr {u v : Cell 9} (h : adjacent u v) : adjacent (takTr u) (takTr v) := by
  unfold adjacent takTr at *
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem takAdj_rf {u v : Cell 9} (h : adjacent u v) : adjacent (takRf u) (takRf v) := by
  unfold adjacent takRf at *
  simp only [Fin.ext_iff, Fin.val_rev] at *
  have := u.2.isLt
  have := v.2.isLt
  omega

theorem takAdj_rows {u v : Cell 9} (h : adjacent u v) :
    u.1.val ≤ v.1.val + 1 ∧ v.1.val ≤ u.1.val + 1 := by
  unfold adjacent at h
  simp only [Fin.ext_iff] at h
  omega

theorem takRowBound (p : List (Cell 9)) (hp : p.IsChain adjacent) (i : ℕ) :
    ∀ (k : ℕ) (hk : i + k < p.length),
      (p[i + k]).1.val ≤ (p[i]'(by omega)).1.val + k ∧
      (p[i]'(by omega)).1.val ≤ (p[i + k]).1.val + k := by
  intro k
  induction k with
  | zero => intro hk; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := takAdj_rows (List.isChain_iff_getElem.mp hp (i + k) (by omega))
    have e : p[i + (k + 1)] = p[i + k + 1] := rfl
    rw [e]
    omega

theorem takVertLen (p : List (Cell 9)) (hp : p.IsChain adjacent) (u v : Cell 9)
    (hu : p.head? = some u) (hv : p.getLast? = some v) (hu0 : u.1.val = 0)
    (hv8 : v.1.val + 1 = 9) : 9 ≤ p.length := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_some_iff] at hu
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at hv
  obtain ⟨h0, rfl⟩ := hu
  obtain ⟨hl, rfl⟩ := hv
  have := (takRowBound p hp 0 (p.length - 1) (by omega)).1
  simp only [Nat.zero_add] at this
  omega

theorem takRowBound' (p : List (Cell 9)) (hp : p.IsChain adjacent) (i j : ℕ) (hij : i ≤ j)
    (hj : j < p.length) :
    (p[j]).1.val ≤ (p[i]'(by omega)).1.val + (j - i) ∧
      (p[i]'(by omega)).1.val ≤ (p[j]).1.val + (j - i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have := takRowBound p hp i k hj
  simpa using this

theorem takTr_inj : Function.Injective takTr := Function.LeftInverse.injective takTr_tr

theorem takRf_inj : Function.Injective takRf := Function.LeftInverse.injective takRf_rf

theorem takCross_tr {q : List (Cell 9)} (h : crossing q) : crossing (q.map takTr) := by
  obtain ⟨hn, hc, u, v, hu, hv, hs⟩ := h
  refine ⟨List.Nodup.map takTr_inj hn,
    List.isChain_map_of_isChain takTr (fun a b h => takAdj_tr h) hc, takTr u, takTr v,
    by simp [hu], by simp [hv], ?_⟩
  unfold spans takTr at *
  rcases hs with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem takCross_rf {q : List (Cell 9)} (h : crossing q) :
    crossing (q.map takRf) ∨ crossing (q.map takRf).reverse := by
  obtain ⟨hn, hc, u, v, hu, hv, hs⟩ := h
  have hn' := List.Nodup.map takRf_inj hn
  rcases hs with hs | hs
  · left
    refine ⟨hn', List.isChain_map_of_isChain takRf (fun a b h => takAdj_rf h) hc, takRf u,
      takRf v, by simp [hu], by simp [hv], Or.inl hs⟩
  · right
    refine ⟨List.nodup_reverse.mpr hn', List.isChain_reverse.mpr
      (List.isChain_map_of_isChain (S := fun x y => adjacent y x) takRf
        (fun a b (h : adjacent a b) => takAdj_symm (takAdj_rf h)) hc),
      takRf v, takRf u, by simp [hv], by simp [hu], Or.inr ?_⟩
    unfold takRf
    simp only [Fin.val_rev]
    omega

theorem takWin_map (σ : Cell 9 → Cell 9) (hσ : ∀ x, σ (σ x) = x)
    (hcross : ∀ q : List (Cell 9), crossing q → ∃ q' : List (Cell 9),
      crossing q' ∧ q'.length = q.length ∧ ∀ x, x ∈ q' ↔ x ∈ q.map σ)
    {p : List (Cell 9)} (hp : winning p) (hpc : crossing (p.map σ)) :
    winning (p.map σ) := by
  refine ⟨hpc, ?_⟩
  rintro ⟨q, hq, hlen, hsub⟩
  obtain ⟨q', hq', hl', hm'⟩ := hcross q hq
  apply hp.2
  refine ⟨q', hq', by rw [hl']; simpa using hlen, fun x hx => ?_⟩
  rw [hm', List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have := hsub y hy
  rw [List.mem_map] at this
  obtain ⟨z, hz, rfl⟩ := this
  rwa [hσ]

theorem takTr_cross (q : List (Cell 9)) (hq : crossing q) : ∃ q' : List (Cell 9),
    crossing q' ∧ q'.length = q.length ∧ ∀ x, x ∈ q' ↔ x ∈ q.map takTr :=
  ⟨q.map takTr, takCross_tr hq, by simp, fun _ => Iff.rfl⟩

theorem takRf_cross (q : List (Cell 9)) (hq : crossing q) : ∃ q' : List (Cell 9),
    crossing q' ∧ q'.length = q.length ∧ ∀ x, x ∈ q' ↔ x ∈ q.map takRf := by
  rcases takCross_rf hq with h | h
  · exact ⟨q.map takRf, h, by simp, fun _ => Iff.rfl⟩
  · exact ⟨(q.map takRf).reverse, h, by simp, fun _ => List.mem_reverse⟩

def takV : Set (List (Cell 9)) :=
  {p | winning p ∧ ∃ u v : Cell 9, p.head? = some u ∧ p.getLast? = some v ∧
    u.1.val = 0 ∧ v.1.val + 1 = 9}

def takH : Set (List (Cell 9)) :=
  {p | winning p ∧ ∃ u v : Cell 9, p.head? = some u ∧ p.getLast? = some v ∧
    u.2.val = 0 ∧ v.2.val + 1 = 9}

theorem takW_eq : {p : List (Cell 9) | winning p} = takV ∪ takH := by
  ext p
  constructor
  · intro hw
    obtain ⟨-, -, u, v, hu, hv, hs⟩ := hw.1
    rcases hs with hs | hs
    · exact Or.inl ⟨hw, u, v, hu, hv, hs⟩
    · exact Or.inr ⟨hw, u, v, hu, hv, hs⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1

theorem takVH_disj : Disjoint takV takH := by
  rw [Set.disjoint_left]
  rintro p ⟨hw, u, v, hu, hv, hu0, hv8⟩ ⟨-, u', v', hu', hv', hu0', hv8'⟩
  rw [hu] at hu'
  rw [hv] at hv'
  cases hu'
  cases hv'
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hu
  cases t with
  | nil =>
    simp at hv
    subst hv
    omega
  | cons x t' =>
    obtain ⟨hn, hc, -⟩ := hw.1
    rw [List.isChain_cons_cons] at hc
    have hadj := hc.1
    apply hw.2
    refine ⟨x :: t', ⟨(List.nodup_cons.mp hn).2, hc.2, x, v, rfl, by simpa using hv, ?_⟩,
      by simp, fun y hy => List.mem_cons_of_mem _ hy⟩
    unfold adjacent at hadj
    unfold spans
    simp only [Fin.ext_iff] at hadj
    omega

theorem takW_len {p : List (Cell 9)} (hw : winning p) : p.length ≤ 81 := by
  have := hw.1.1.length_le_card
  simpa using this

theorem takV_fin : takV.Finite :=
  (List.finite_length_le (Cell 9) 81).subset (fun _ hp => takW_len hp.1)

theorem takH_fin : takH.Finite :=
  (List.finite_length_le (Cell 9) 81).subset (fun _ hp => takW_len hp.1)

theorem takH_eq : takH = (List.map takTr) '' takV := by
  ext p
  constructor
  · rintro ⟨hw, u, v, hu, hv, hu0, hv8⟩
    refine ⟨p.map takTr, ⟨takWin_map takTr takTr_tr takTr_cross hw (takCross_tr hw.1),
      takTr u, takTr v, by simp [hu], by simp [hv], hu0, hv8⟩, ?_⟩
    simp [List.map_map, Function.comp_def, takTr_tr]
  · rintro ⟨q, ⟨hw, u, v, hu, hv, hu0, hv8⟩, rfl⟩
    exact ⟨takWin_map takTr takTr_tr takTr_cross hw (takCross_tr hw.1), takTr u, takTr v,
      by simp [hu], by simp [hv], hu0, hv8⟩

theorem takRf_V {p : List (Cell 9)} (hp : p ∈ takV) : p.map takRf ∈ takV := by
  obtain ⟨hw, u, v, hu, hv, hu0, hv8⟩ := hp
  have hc : crossing (p.map takRf) :=
    ⟨List.Nodup.map takRf_inj hw.1.1,
      List.isChain_map_of_isChain takRf (fun a b h => takAdj_rf h) hw.1.2.1, takRf u, takRf v,
      by simp [hu], by simp [hv], Or.inl ⟨hu0, hv8⟩⟩
  exact ⟨takWin_map takRf takRf_rf takRf_cross hw hc, takRf u, takRf v, by simp [hu],
    by simp [hv], hu0, hv8⟩

theorem takMapFix {p : List (Cell 9)} (h : p.map takRf = p) : ∀ x ∈ p, takRf x = x := by
  induction p with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.cons.injEq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

def takL0 : List (Cell 9) := List.ofFn (fun i : Fin 9 => ((i, 4) : Cell 9))

theorem takL0_mem {x : Cell 9} (hx : x ∈ takL0) : x.2.val = 4 := by
  unfold takL0 at hx
  rw [List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  rfl

theorem takL0_V : takL0 ∈ takV := by
  have hc : crossing takL0 := by
    refine ⟨?_, ?_, ((0 : Fin 9), (4 : Fin 9)), ((8 : Fin 9), (4 : Fin 9)), rfl, rfl,
      Or.inl ⟨rfl, rfl⟩⟩
    · unfold takL0
      rw [List.nodup_ofFn]
      intro i j h
      simpa using h
    · rw [List.isChain_iff_getElem]
      intro i hi
      simp only [takL0, List.getElem_ofFn, adjacent, Fin.ext_iff]
      right
      simp
  refine ⟨⟨hc, ?_⟩, ((0 : Fin 9), (4 : Fin 9)), ((8 : Fin 9), (4 : Fin 9)), rfl, rfl, rfl, rfl⟩
  rintro ⟨q, ⟨hn, hch, u, v, hu, hv, hs⟩, hlen, hsub⟩
  have hu4 : u.2.val = 4 := by
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hu
    exact takL0_mem (hsub u List.mem_cons_self)
  have hl : takL0.length = 9 := by simp [takL0]
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := takVertLen q hch u v hu hv h1 h2
    omega
  · omega

theorem takFix_eq {p : List (Cell 9)} (hp : p ∈ takV) (hfix : p.map takRf = p) : p = takL0 := by
  obtain ⟨⟨⟨hn, hc, -⟩, -⟩, u, v, hu, hv, hu0, hv8⟩ := hp
  have hcol : ∀ x ∈ p, x.2.val = 4 := by
    intro x hx
    have h := takMapFix hfix x hx
    unfold takRf at h
    have h2 := congrArg (fun y : Cell 9 => y.2.val) h
    simp only [Fin.val_rev] at h2
    have := x.2.isLt
    omega
  have hge := takVertLen p hc u v hu hv hu0 hv8
  have hle : p.length ≤ 9 := by
    have hnd : (p.map Prod.fst).Nodup := by
      refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hn
      exact Prod.ext hxy (Fin.ext ((hcol x hx).trans (hcol y hy).symm))
    have := hnd.length_le_card
    simpa using this
  have hlen : p.length = 9 := le_antisymm hle hge
  rw [List.head?_eq_getElem?, List.getElem?_eq_some_iff] at hu
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at hv
  obtain ⟨h0, rfl⟩ := hu
  obtain ⟨hl, rfl⟩ := hv
  apply List.ext_getElem (by simp [hlen, takL0])
  intro k hk1 hk2
  have hrow1 := (takRowBound' p hc 0 k (Nat.zero_le k) hk1).1
  have hrow2 := (takRowBound' p hc k (p.length - 1) (by omega) (by omega)).1
  have hcolk := hcol p[k] (List.getElem_mem hk1)
  simp only [takL0, List.getElem_ofFn]
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · simp only [Nat.sub_zero] at hrow1
    show (p[k]).1.val = k
    omega
  · exact hcolk

theorem takV_odd : takV.ncard % 2 = 1 := by
  classical
  have : Fintype takV := takV_fin.fintype
  let f : Function.End takV := fun p => ⟨p.1.map takRf, takRf_V p.2⟩
  have hf : f ^ 2 ^ 1 = 1 := by
    rw [pow_one, sq]
    funext p
    apply Subtype.ext
    show List.map takRf (List.map takRf p.1) = p.1
    simp [List.map_map, Function.comp_def, takRf_rf]
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hf
  have hone : Fintype.card (Function.fixedPoints f) = 1 := by
    rw [Fintype.card_eq_one_iff]
    have hx0 : f ⟨takL0, takL0_V⟩ = ⟨takL0, takL0_V⟩ := by
      apply Subtype.ext
      show List.map takRf takL0 = takL0
      decide
    refine ⟨⟨⟨takL0, takL0_V⟩, hx0⟩, fun y => ?_⟩
    exact Subtype.ext (Subtype.ext (takFix_eq y.1.2 (congrArg Subtype.val y.2)))
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [hone] at hmod
  exact hmod

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a309514.main) := by
  rintro ⟨-, -, -, h9, -⟩
  have hH : takH.ncard = takV.ncard := by
    rw [takH_eq, Set.ncard_image_of_injective _ (List.map_injective_iff.mpr takTr_inj)]
  have hU : (takV ∪ takH).ncard = takV.ncard + takH.ncard :=
    Set.ncard_union_eq takVH_disj takV_fin takH_fin
  have h := takV_odd
  unfold a at h9
  rw [takW_eq, hU, hH] at h9
  omega
