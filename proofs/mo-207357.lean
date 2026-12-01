import OMAStatements.S_mo_207357

namespace OMA.MO207357

open OMA.S_mo_207357
/- The 18 rows each contain nine lattice points. A parent edge goes along
its antidiagonal toward the main diagonal, then toward the origin. -/
private abbrev V := Fin 18 × Fin 9

private def x (v : V) : ℕ := 2*v.2.val + v.1.val%2
private def y (v : V) : ℕ := v.1.val
private def enc (i j : ℕ) : V :=
  (⟨j%18, Nat.mod_lt _ (by decide)⟩, ⟨(i/2)%9, Nat.mod_lt _ (by decide)⟩)
private def point (v : V) : ℝ × ℝ := (x v, y v)
private def root : V := (0,0)
private def parent (v : V) : V :=
  if x v < y v then enc (x v+1) (y v-1)
  else if y v < x v then enc (x v-1) (y v+1)
  else enc (x v-1) (y v-1)
private def rank (v : V) : ℕ :=
  18*(x v + y v) + (x v - y v) + (y v - x v)

private theorem rank_drop : ∀ v : V, v ≠ root → rank (parent v) < rank v := by
  rintro ⟨i,j⟩
  revert j
  fin_cases i <;> decide

private def edges : Finset (Sym2 V) :=
  (Finset.univ.erase root).image fun v => s(v, parent v)
private def graph : SimpleGraph V := SimpleGraph.fromEdgeSet (edges : Set (Sym2 V))

private theorem par_adj {v : V} (h : v ≠ root) : graph.Adj v (parent v) := by
  refine ⟨Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩, rfl⟩, ?_⟩
  intro he
  have hh := rank_drop v h
  rw [← he] at hh
  omega

private theorem connected : graph.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable graph).mpr ⟨root, ?_⟩
  intro v
  induction v using (measure rank).wf.induction with
  | h v ih =>
    by_cases hv : v = root
    · subst v; rfl
    · exact (ih (parent v) (rank_drop v hv)).trans (par_adj hv).reachable.symm

private theorem is_tree : graph.IsTree := by
  classical
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨connected, le_antisymm ?_ connected.card_vert_le_card_edgeSet_add_one⟩
  have hsub : graph.edgeSet ⊆ (edges : Set (Sym2 V)) := by
    rw [graph, SimpleGraph.edgeSet_fromEdgeSet]
    exact Set.sdiff_subset
  have hnum := Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective _)
  have he : edges.card ≤ (Finset.univ.erase root).card := Finset.card_image_le
  have hb : Nat.card (edges : Set (Sym2 V)) = edges.card := Set.ncard_coe_finset _
  have hv : Nat.card V = 162 := by simp [V, Nat.card_eq_fintype_card]
  simp [V, Finset.card_erase_of_mem] at he
  omega

private theorem point_enc (i j : ℕ) (hi : i ≤ 17) (hj : j ≤ 17) (he : i%2 = j%2) :
    point (enc i j) = ((i : ℝ),(j : ℝ)) := by
  have hj' : j % 18 = j := Nat.mod_eq_of_lt (by omega)
  have hi' : i / 2 % 9 = i/2 := Nat.mod_eq_of_lt (by omega)
  change (((2*(i/2%9)+(j%18)%2 : ℕ) : ℝ), ((j%18 : ℕ) : ℝ)) = _
  rw [hj', hi', ← he, show 2*(i/2)+i%2 = i by omega]

private theorem pinj : Function.Injective point := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  have hx' : ((2*b.val + a.val%2 : ℕ) : ℝ) = ((2*d.val+c.val%2 : ℕ) : ℝ) := congrArg Prod.fst he
  have hy' : (a.val : ℝ) = c.val := congrArg Prod.snd he
  have hx : 2*b.val + a.val%2 = 2*d.val+c.val%2 := by exact_mod_cast hx'
  have hy : a.val = c.val := by exact_mod_cast hy'
  exact Prod.ext (Fin.ext hy) (Fin.ext (show b.val = d.val by omega))

private theorem plen (v w : V) :
    edgeLength point s(v,w) =
      Real.sqrt ((((x v : ℤ) - x w)^2 + ((y v : ℤ) - y w)^2 : ℤ) : ℝ) := by
  change Real.sqrt _ = Real.sqrt _
  push_cast
  rfl

private theorem min_sq (v w : V) (hne : v ≠ w) :
    2 ≤ ((x v : ℤ) - x w)^2 + ((y v : ℤ) - y w)^2 := by
  let a : ℤ := (x v : ℤ) - x w
  let b : ℤ := (y v : ℤ) - y w
  change 2 ≤ a^2+b^2
  have hj : (a-b)%2 = 0 := by dsimp [a,b,x,y]; omega
  have hne' : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    apply hne
    apply pinj
    apply Prod.ext
    · change (x v : ℝ) = x w
      exact_mod_cast (sub_eq_zero.mp h.1 : (x v : ℤ) = x w)
    · change (y v : ℝ) = y w
      exact_mod_cast (sub_eq_zero.mp h.2 : (y v : ℤ) = y w)
  by_contra! h
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b]
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a]
  obtain ⟨hal,hau⟩ := ha
  obtain ⟨hbl,hbu⟩ := hb
  have hcase : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hcase' : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases hcase with h1|h1|h1 <;> rcases hcase' with h2|h2|h2 <;>
    solve | norm_num [h1,h2] at hj | norm_num [h1,h2] at h | norm_num [h1,h2] at hne'

private theorem par_sq : ∀ v : V, v ≠ root →
    ((x v : ℤ) - x (parent v))^2 + ((y v : ℤ) - y (parent v))^2 = 2 := by
  rintro ⟨i,j⟩
  revert j
  fin_cases i <;> decide

private theorem length_graph : treeLength point graph = 161 * Real.sqrt 2 := by
  classical
  have hn := is_tree.card_edgeFinset
  have hc : graph.edgeFinset.card = 161 := by
    simp [V] at hn
    omega
  unfold treeLength
  calc
    _ = ∑ _e ∈ graph.edgeFinset, Real.sqrt 2 := by
      apply Finset.sum_congr rfl
      intro e he
      have hset : e ∈ graph.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      rw [graph, SimpleGraph.edgeSet_fromEdgeSet] at hset
      have hes : e ∈ edges := hset.1
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hes
      rw [plen, par_sq v (Finset.mem_erase.mp hv).1]
      norm_num
    _ = _ := by simp [hc, nsmul_eq_mul]

private theorem shortest (H : SimpleGraph V) (hH : H.IsTree) :
    treeLength point graph ≤ treeLength point H := by
  classical
  have hn := hH.card_edgeFinset
  have hc : H.edgeFinset.card = 161 := by simp [V] at hn; omega
  rw [length_graph]
  calc
    _ = ∑ _e ∈ H.edgeFinset, Real.sqrt 2 := by simp [hc, nsmul_eq_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro e
      induction e using Sym2.ind with
      | _ v w =>
        intro he
        rw [plen]
        apply Real.sqrt_le_sqrt
        exact_mod_cast min_sq v w (SimpleGraph.mem_edgeFinset.mp he).ne

private theorem diag_cert : ∀ i j : Fin 17, (i.val+j.val)%2 = 1 →
    let u := enc i.val (j.val+1)
    let v := enc (i.val+1) j.val
    (u ≠ root ∧ parent u = v) ∨ (v ≠ root ∧ parent v = u) := by
  intro i
  fin_cases i <;> decide

private theorem line (i j : ℕ) (hi : i ≤ 16) (hj : j ≤ 16)
    (hp : (i+j)%2 = 1) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ u v, graph.Adj u v ∧ ((i : ℝ)+t, (j : ℝ)+1-t) ∈ segment ℝ (point u) (point v) := by
  let u := enc i (j+1)
  let v := enc (i+1) j
  refine ⟨u, v, ?_, ?_⟩
  · rcases diag_cert ⟨i, by omega⟩ ⟨j, by omega⟩ hp with ⟨h, hh⟩ | ⟨h, hh⟩
    · change parent u = v at hh
      rw [← hh]
      exact par_adj h
    · change parent v = u at hh
      rw [← hh]
      exact (par_adj h).symm
  · rw [show point u = _ from point_enc i (j+1) (by omega) (by omega) (by omega),
        show point v = _ from point_enc (i+1) j (by omega) (by omega) (by omega)]
    refine ⟨1-t, t, by linarith, ht, by ring, ?_⟩
    apply Prod.ext <;> simp [smul_eq_mul] <;> ring

/- For a square shifted from a lattice cell, use the common lattice
corner if it belongs to the tree. Otherwise the two adjacent antidiagonals
cover the two cases for the sum of the fractional parts. -/
private theorem covers : meetsSquares point graph 17 := by
  intro a b ha ha' hb hb'
  norm_num at ha' hb'
  let i := ⌊a⌋₊
  let j := ⌊b⌋₊
  have hi : (i : ℝ) ≤ a := Nat.floor_le ha
  have hj : (j : ℝ) ≤ b := Nat.floor_le hb
  have hi' : a < (i : ℝ)+1 := Nat.lt_floor_add_one _
  have hj' : b < (j : ℝ)+1 := Nat.lt_floor_add_one _
  have hi16 : i ≤ 16 := by exact_mod_cast (by linarith : (i : ℝ) ≤ 16)
  have hj16 : j ≤ 16 := by exact_mod_cast (by linarith : (j : ℝ) ≤ 16)
  by_cases h : (i+j)%2 = 1
  · let t := a-(i : ℝ)
    have ht : 0 ≤ t := sub_nonneg.mpr hi
    have ht' : t ≤ 1 := by dsimp [t]; linarith
    by_cases hlow : t + (b-j) ≤ 1
    · refine ⟨((i : ℝ)+t, (j : ℝ)+1-t), ⟨?_, ?_⟩, ⟨?_, ?_⟩,
        Or.inr (line i j hi16 hj16 h t ht ht')⟩ <;> dsimp [t] at * <;> linarith
    · have hi15 : i ≤ 15 := by
        by_contra! hn
        have he : i = 16 := by omega
        dsimp [t] at hlow
        rw [he] at hlow
        norm_num at hlow
        linarith
      have hj15 : j ≤ 15 := by
        by_contra! hn
        have he : j = 16 := by omega
        rw [he] at hlow
        norm_num at hlow
        linarith
      refine ⟨(((i+1 : ℕ) : ℝ)+t, ((j+1 : ℕ) : ℝ)+1-t), ⟨?_, ?_⟩, ⟨?_, ?_⟩,
        Or.inr (line (i+1) (j+1) (by omega) (by omega) (by omega) t ht ht')⟩ <;>
        dsimp [t] at * <;> push_cast <;> linarith
  · refine ⟨(((i+1 : ℕ) : ℝ), ((j+1 : ℕ) : ℝ)), ⟨?_, ?_⟩, ⟨?_, ?_⟩,
      Or.inl ⟨enc (i+1) (j+1), point_enc _ _ (by omega) (by omega) (by omega)⟩⟩ <;>
      dsimp <;> push_cast <;> linarith

end OMA.MO207357

open OMA.MO207357 OMA.S_mo_207357 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207357.main) := by
  intro h
  have hmem : 161*Real.sqrt 2 ∈ admissibleLengths 17 :=
    ⟨V, inferInstance, point, graph, pinj, is_tree, shortest, covers, length_graph.symm⟩
  have hle := (h 4).2 hmem
  norm_num at hle
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h2' : Real.sqrt 2 < 1.42 := by nlinarith [Real.sqrt_nonneg 2]
  have h3' : 1.7 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  linarith
