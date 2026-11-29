import OMAStatements.S_mo_37621

namespace OMA.S_mo_37621

open Order Ordinal

private theorem natInj : Function.Injective natSet := by
  intro m n h
  exact_mod_cast Ordinal.toZFSet_injective h

private theorem usualInj : Function.Injective usual := by
  intro z w h
  let p : {p : ℕ × ℕ // (p.1:ℤ)-p.2 = z} :=
    ⟨(z.toNat,(-z).toNat),by dsimp; omega⟩
  have hx : ZFSet.pair (natSet p.val.1) (natSet p.val.2) ∈ usual z :=
    ZFSet.mem_range_self p
  rw [h] at hx
  obtain ⟨q,hq⟩ := ZFSet.mem_range.mp hx
  have he := ZFSet.pair_inj.mp hq
  have a := natInj he.1
  have b := natInj he.2
  exact p.property.symm.trans (by rw [← a,← b]; exact q.property)

private theorem pairRank (a b : ZFSet.{0}) :
    (ZFSet.pair a b).rank = succ (succ (max a.rank b.rank)) := by
  simp only [ZFSet.pair,ZFSet.rank_pair,ZFSet.rank_singleton,← Order.succ_max,max_eq_right (le_max_left _ _)]

private theorem left_le (a b : ZFSet.{0}) : a.rank ≤ (ZFSet.pair a b).rank := by
  rw [pairRank]
  exact (le_max_left _ _).trans ((le_succ _).trans (le_succ _))

private theorem zeroRank : ω ≤ (usual 0).rank := by
  apply omega0_le.mpr
  intro n
  let q : {q : ℕ × ℕ // (q.1:ℤ) - q.2 = 0} := ⟨(n,n),by simp⟩
  have hin : ZFSet.pair (natSet n) (natSet n) ∈ usual 0 := ZFSet.mem_range_self q
  have eqn : (natSet n).rank = n := rank_toZFSet _
  exact eqn ▸ (left_le (natSet n) (natSet n)).trans (ZFSet.rank_lt_of_mem hin).le

private theorem graphHigh (f : ℤ → ℤ → ℤ) : ω < (graph usual f).rank := by
  let c := usual 0
  have hin : ZFSet.pair (ZFSet.pair c c) (usual (f 0 0)) ∈ graph usual f :=
    ZFSet.mem_range_self ((0,0):ℤ×ℤ)
  exact ((zeroRank.trans (left_le c c)).trans (left_le _ _)).trans_lt (ZFSet.rank_lt_of_mem hin)

private theorem closePair {a b : ZFSet.{0}} (ha : a.rank < ω) (hb : b.rank < ω) :
    (ZFSet.pair a b).rank < ω := by
  rw [pairRank]
  exact isSuccLimit_omega0.succ_lt (isSuccLimit_omega0.succ_lt (max_lt ha hb))

private theorem rangeLow {I : Type} (f : I → ZFSet.{0}) (h : ∀ i, (f i).rank < ω) :
    (ZFSet.range f).rank ≤ ω := by
  apply ZFSet.rank_le_iff.mpr
  intro a ha
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp ha
  exact h i

private theorem pairLt {a b c d : ZFSet.{0}} (ha : a.rank < c.rank) (hb : b.rank < d.rank) :
    (ZFSet.pair a b).rank < (ZFSet.pair c d).rank := by
  rw [pairRank,pairRank]
  exact succ_lt_succ (succ_lt_succ (max_lt_max ha hb))

end OMA.S_mo_37621

open OMA.S_mo_37621 Ordinal in
theorem OMA.solution : type_of% @OMA.S_mo_37621.main := by
  let e : ℤ → ZFSet.{0} := natSet ∘ Encodable.encode
  refine ⟨usualInj,e,natInj.comp Encodable.encode_injective,?_⟩
  have hf (z : ℤ) : (e z).rank < ω := by
    simpa only [e,Function.comp_apply,natSet,rank_toZFSet] using natCast_lt_omega0 (Encodable.encode z)
  have hg (f : ℤ → ℤ → ℤ) : (graph e f).rank ≤ ω :=
    rangeLow _ fun p => closePair (closePair (hf p.1) (hf p.2)) (hf (f p.1 p.2))
  have hbig : ω < (ZFSet.range usual).rank :=
    zeroRank.trans_lt (ZFSet.rank_lt_of_mem (ZFSet.mem_range_self (f := usual) 0))
  exact pairLt ((rangeLow e hf).trans_lt hbig)
    (pairLt ((hg _).trans_lt (graphHigh _)) ((hg _).trans_lt (graphHigh _)))
