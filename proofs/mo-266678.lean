import OMAStatements.S_mo_266678
open OMA.S_mo_266678 Function
namespace Syzygies
private structure Cfg where
  n : ℕ
  a : ℕ
  s : ℕ
  hn : 2 ≤ n
  ha : 2 ≤ a
  hs : 1 ≤ s
  hsn : s ≤ n-1

namespace Cfg
variable (c : Cfg)
private abbrev F := endpoint c.n c.a c.s
private abbrev T := step c.n c.a c.s
private abbrev Pair := ℤ × ℤ
private def R (x : ℤ) := (c.s:ℤ)+c.a-1-x
private def delta (x : ℤ) : ℤ := if x%(c.n:ℤ)<c.s then 0 else 1
private lemma fval (x : ℤ) : c.F x = x+c.a+c.delta x := rfl
private lemma modBounds (x : ℤ) : 0 ≤ x%(c.n:ℤ) ∧ x%(c.n:ℤ)<c.n := by
  have hn := c.hn
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
private lemma bounds (x : ℤ) : 0 ≤ c.delta x ∧ c.delta x ≤ 1 := by unfold delta; split <;> omega
private lemma monoF : Monotone c.F := by
  intro x y h
  rcases h.eq_or_lt with rfl|hlt
  · rfl
  · rw [c.fval,c.fval]; have := c.bounds x; have := c.bounds y; omega

private lemma nextMod (x : ℤ) : (x+1)%(c.n:ℤ) =
    if x%(c.n:ℤ)+1=c.n then 0 else x%(c.n:ℤ)+1 := by
  have := c.modBounds x
  have hn := c.hn
  rw [Int.add_emod]
  rw [Int.emod_eq_of_lt (by decide : 0 ≤ (1:ℤ)) (by omega : (1:ℤ) < c.n)]
  split <;> rename_i h
  · rw [h,Int.emod_self]
  · exact Int.emod_eq_of_lt (by omega) (by omega)

private lemma collapse {x z : ℤ} (h : x<z) : c.F x=c.F z ↔ z=x+1 ∧ z%(c.n:ℤ)=0 := by
  have hs := c.hs
  have hsn := c.hsn
  have hn := c.hn
  rw [c.fval,c.fval]
  constructor
  · intro he
    have := c.bounds x; have := c.bounds z
    have hz : z=x+1 := by omega
    subst z
    refine ⟨rfl,?_⟩
    rw [c.nextMod]
    dsimp [delta] at he
    rw [c.nextMod] at he
    split_ifs at he ⊢ <;> omega
  · rintro ⟨rfl,hm⟩
    rw [c.nextMod] at hm
    have hb := c.modBounds x
    dsimp [delta]
    rw [c.nextMod]
    split_ifs at hm ⊢ <;> omega

private lemma transF {u : ℤ} (hu : u%(c.n:ℤ)=0) (x : ℤ) : c.F (x+u) = c.F x+u := by
  simp [F,endpoint,Int.add_emod x u,hu]
  ring

private def shift (u : ℤ) (p : Pair) : Pair := (p.1+u,p.2+u)
private lemma transIter {u : ℤ} (hu : u%(c.n:ℤ)=0) (j : ℕ) (p : Pair) :
    c.T^[j] (shift u p) = shift u (c.T^[j] p) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih]
    exact Prod.ext rfl (c.transF hu _)

private lemma reflected (t : ℤ) : c.delta ((c.s:ℤ)-1-t) = c.delta t := by
  let N : ℤ := c.n
  let y := t%N
  have hb := c.modBounds t
  change 0 ≤ y ∧ y<N at hb
  have hs : (1:ℤ) ≤ c.s := by exact_mod_cast c.hs
  have hsN : (c.s:ℤ) < N := by dsimp [N]; have := c.hsn; have := c.hn; omega
  have e : ((c.s:ℤ)-1-t)%N = ((c.s:ℤ)-1-y)%N := by
    dsimp [y]; simp only [Int.sub_emod_emod]
  unfold delta
  change (if ((c.s:ℤ)-1-t)%N < c.s then (0:ℤ) else 1) = (if y<c.s then 0 else 1)
  rw [e]
  by_cases h : y < c.s
  · rw [Int.emod_eq_of_lt (by omega) (by omega),if_pos h,if_pos (by omega)]
  · have he : ((c.s:ℤ)-1-y)%N = ((c.s:ℤ)-1-y+N)%N := by simp
    rw [he,Int.emod_eq_of_lt (by omega) (by omega),if_neg h,if_neg (by omega)]

private lemma inverseBound (x v : ℤ) : c.F x ≤ v ↔ x ≤ c.R (c.F (c.R v)) := by
  have he : c.R v = (c.s:ℤ)-1-(v-c.a) := by unfold R; ring
  rw [c.fval,c.fval,he,c.reflected]
  unfold R
  by_cases h : x=v-c.a
  · subst x
    have := c.bounds (v-c.a)
    omega
  · have := c.bounds x; have := c.bounds (v-c.a); omega

private lemma reflectBound (x v : ℤ) : c.F x ≤ c.R v ↔ x ≤ c.R (c.F v) := by
  rw [c.inverseBound,show c.R (c.R v) = v by unfold R; ring]

private abbrev e : Pair := (-1,0)
private def low := ((c.s:ℤ)+c.a-1,(c.s:ℤ)+c.a)
private def high := ((c.s:ℤ)+c.a,(c.s:ℤ)+c.a+1)
private def hit (j : ℕ) := ∃ p : Pair, c.T^[j] p=e
private lemma rectangle (j : ℕ) (p : Pair) :
    c.T^[j] p=e ↔
      c.R (c.T^[j] c.high).2 < p.1 ∧ p.1 ≤ c.R (c.T^[j] c.low).2 ∧
      c.R (c.T^[j] c.high).1 < p.2 ∧ p.2 ≤ c.R (c.T^[j] c.low).1 := by
  induction j generalizing p with
  | zero =>
    rcases p with ⟨x,z⟩
    simp only [iterate_zero_apply,low,high,R,e,Prod.mk.injEq]
    omega
  | succ j ih =>
    rw [iterate_succ_apply,ih]
    simp only [iterate_succ_apply',T,step]
    change (_ < p.2 ∧ p.2 ≤ _ ∧ _ < c.F p.1 ∧ c.F p.1 ≤ _) ↔ _
    have hlt (x w : ℤ) : c.R w < c.F x ↔ c.R (c.F w) < x := by
      simpa only [not_le] using not_congr (c.reflectBound x w)
    rw [hlt,c.reflectBound]
    tauto

private lemma hitIff (j : ℕ) : c.hit j ↔
    (c.T^[j] c.low).1 < (c.T^[j] c.high).1 ∧ (c.T^[j] c.low).2 < (c.T^[j] c.high).2 := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨a,b,d,f⟩ := (c.rectangle _ _).mp hp
    unfold R at *
    omega
  · rintro ⟨h1,h2⟩
    refine ⟨(c.R (c.T^[j] c.low).2,c.R (c.T^[j] c.low).1),(c.rectangle _ _).mpr ?_⟩
    unfold R
    exact ⟨by dsimp; omega,le_rfl,by dsimp; omega,le_rfl⟩

private lemma gap (j : ℕ) (p : Pair) :
    ((c.T^[j] p).1 ≤ (c.T^[j] c.low).1 ∨ (c.T^[j] c.high).1 ≤ (c.T^[j] p).1) ∧
    ((c.T^[j] p).2 ≤ (c.T^[j] c.low).2 ∨ (c.T^[j] c.high).2 ≤ (c.T^[j] p).2) := by
  induction j with
  | zero => simp only [iterate_zero_apply,low,high]; omega
  | succ j ih =>
    simp only [iterate_succ_apply',T,step]
    exact ⟨ih.2,ih.1.imp (fun h => c.monoF h) (fun h => c.monoF h)⟩

private lemma hitNext (j : ℕ) : c.hit (j+1) ↔ c.hit j ∧ (c.T^[j] c.high).1%(c.n:ℤ)≠0 := by
  have pre : c.hit (j+1) → c.hit j := fun ⟨p,h⟩ => ⟨c.T p,by rwa [iterate_succ_apply] at h⟩
  have he := c.hitIff (j+1)
  simp only [iterate_succ_apply',T,step] at he
  constructor
  · intro h
    obtain ⟨p,hp⟩ := pre h
    refine ⟨pre h,fun hm => ?_⟩
    let u := (c.T^[j] c.high).1
    have hg := (c.gap j (shift u p)).1
    rw [c.transIter hm,hp] at hg
    change -1+u ≤ (c.T^[j] c.low).1 ∨ u ≤ -1+u at hg
    have hl := ((c.hitIff j).mp (pre h)).1
    have eqn := (c.collapse hl).mpr ⟨by dsimp [u] at *; omega,hm⟩
    exact (ne_of_lt (he.mp h).2) eqn
  · rintro ⟨h,hm⟩
    obtain ⟨h1,h2⟩ := (c.hitIff j).mp h
    exact he.mpr ⟨h2,lt_of_le_of_ne (c.monoF h1.le) (fun heq => hm ((c.collapse h1).mp heq).2)⟩


private def good (j : ℕ) := ∀ i : ℕ, 1 ≤ i → i ≤ j →
    (c.T^[i] ((c.s:ℤ),(c.s:ℤ)+c.a)).1%(c.n:ℤ) ≠ 0

private lemma hitGood (j : ℕ) : c.hit j ↔ c.good j := by
  have hstart : c.T ((c.s:ℤ),(c.s:ℤ)+c.a) = c.high := by
    have hsn : (c.s:ℤ) < c.n := by have := c.hn; have := c.hsn; omega
    simp [T,step,endpoint,high,Int.emod_eq_of_lt (Int.natCast_nonneg _) hsn]
  induction j with
  | zero =>
    exact ⟨fun _ i hi hi' => by omega,fun _ => ⟨e,rfl⟩⟩
  | succ j ih =>
    rw [c.hitNext j]
    constructor
    · rintro ⟨hj,hn⟩ i hi hle
      rcases Nat.eq_or_lt_of_le hle with rfl|hlt
      · simpa only [iterate_succ_apply,hstart] using hn
      · exact ih.mp hj i hi (by omega)
    · intro h
      refine ⟨ih.mpr (fun i hi hi' => h i hi (by omega)),?_⟩
      simpa only [iterate_succ_apply,hstart] using h (j+1) (by omega) le_rfl

private def proper (p : Pair) := p.1<p.2 ∧ p.2<c.F p.1
private def valid (p : Pair) := p.1<p.2 ∧ p.2≤c.F p.1
private def first (p : Pair) (i : ℕ) := c.valid p ∧ projectiveAt c.n c.a c.s p i ∧
    ∀ j < i, ¬ projectiveAt c.n c.a c.s p j

private lemma firstHit (j : ℕ) : (∃ p : Pair, c.first p (j+1)) ↔ c.hit j := by
  have he : c.proper e := by
    have := c.bounds (-1)
    have ha := c.ha
    change (-1:ℤ)<0 ∧ 0<c.F (-1)
    rw [c.fval]
    omega
  have back {p : Pair} (h : c.proper (c.T p)) : c.proper p := by
    obtain ⟨h1,h2⟩ := h
    change p.2 < c.F p.1 at h1
    change c.F p.1 < c.F p.2 at h2
    exact ⟨lt_of_not_ge (fun hp => (not_le_of_gt h2) (c.monoF hp)),h1⟩
  constructor
  · rintro ⟨p,hvalid,hlast,hearly⟩
    have pref (l : ℕ) (hl : l ≤ j) : c.proper (c.T^[l] p) := by
      induction l with
      | zero =>
        refine ⟨hvalid.1,lt_of_le_of_ne hvalid.2 (hearly 0 (by omega))⟩
      | succ l ih =>
        obtain ⟨h1,h2⟩ := ih (by omega)
        have hn := hearly (l+1) (by omega)
        change (c.T^[l+1] p).2 ≠ c.F (c.T^[l+1] p).1 at hn
        rw [iterate_succ_apply'] at hn ⊢
        exact ⟨h2,lt_of_le_of_ne (c.monoF h1.le) hn⟩
    let q := c.T^[j] p
    have hq : c.proper q := pref _ le_rfl
    change (c.T^[j+1] p).2 = c.F (c.T^[j+1] p).1 at hlast
    rw [iterate_succ_apply'] at hlast
    have hc := (c.collapse hq.1).mp hlast
    change q.2=q.1+1 ∧ q.2%(c.n:ℤ)=0 at hc
    have hm : (-q.2)%(c.n:ℤ)=0 := Int.emod_eq_zero_of_dvd (dvd_neg.mpr (Int.dvd_of_emod_eq_zero hc.2))
    refine ⟨shift (-q.2) p,?_⟩
    rw [c.transIter hm]
    change (q.1+-q.2,q.2+-q.2) = ((-1:ℤ),0)
    exact Prod.ext (by omega) (by omega)
  · rintro ⟨p,hp⟩
    have hback (i : ℕ) (v : Pair) (h : c.proper (c.T^[i] v)) : c.proper v := by
      induction i generalizing v with
      | zero => exact h
      | succ i ih =>
        rw [iterate_succ_apply] at h
        exact back (ih _ h)
    have hent : c.proper (c.T^[j] p) := hp ▸ he
    have hj (i : ℕ) (hi : i ≤ j) : c.proper (c.T^[i] p) := by
      apply hback (j-i)
      simpa only [← iterate_add_apply,Nat.sub_add_cancel hi] using hent
    have h0 : c.proper p := hj 0 (Nat.zero_le _)
    refine ⟨p,⟨h0.1,h0.2.le⟩,?_,fun i hi => (hj i (by omega)).2.ne⟩
    change (c.T^[j+1] p).2 = c.F (c.T^[j+1] p).1
    rw [iterate_succ_apply',hp]
    change c.F (-1)=c.F 0
    exact (c.collapse (by decide : (-1:ℤ)<0)).mpr ⟨by decide,Int.zero_emod _⟩

private lemma dims (c : Cfg) : dominant c.n c.a c.s = finitistic c.n c.a c.s := by
  apply le_antisymm
  · apply ENat.forall_natCast_le_iff_le.mp
    intro k hk
    cases k with
    | zero => simp
    | succ j =>
      have hg : c.good j := by
        intro i hi hij hev
        have hd : dominant c.n c.a c.s ≤ (i:ENat) := sInf_le ⟨i,rfl,hi,hev⟩
        have : j+1 ≤ i := by exact_mod_cast hk.trans hd
        omega
      obtain ⟨p,hp⟩ := (c.firstHit j).mpr ((c.hitGood j).mpr hg)
      exact le_sSup ⟨j+1,p.1,p.2,rfl,hp.1.1,hp.1.2,hp.2⟩
  · apply sSup_le
    rintro _ ⟨k,x,z,rfl,hx,hz,hp,he⟩
    cases k with
    | zero => simp
    | succ j =>
      have hfirst : c.first (x,z) (j+1) := ⟨⟨hx,hz⟩,hp,he⟩
      have hg := (c.hitGood j).mp ((c.firstHit j).mp ⟨_,hfirst⟩)
      apply le_sInf
      rintro _ ⟨i,rfl,hi,hev⟩
      have hlt : ¬ i ≤ j := fun hij => hg i hi hij hev
      exact_mod_cast (show j+1 ≤ i by omega)

end Cfg
end Syzygies

open Syzygies in
theorem OMA.solution : type_of% @OMA.S_mo_266678.main := by
  intro n a s hn ha hs hsn
  exact Cfg.dims ⟨n,a,s,hn,ha,hs,hsn⟩
