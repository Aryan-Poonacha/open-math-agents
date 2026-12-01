import OMAStatements.S_mo_297131
open Finset
open scoped Classical
namespace FixedPointCovers

private lemma halfMiss {a e q : ℕ} (hq : 0 < q) (h : a ≤ q*e) :
    2*a^q ≤ (a+e)^q := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have h' := Nat.mul_le_mul_left (a^j) h
  have hb := pow_add_mul_le_add_pow (a := a) (b := e) (by omega) (by omega) (j+1)
  simp only [Nat.add_sub_cancel,pow_succ] at hb ⊢
  nlinarith only [hb,h']

private lemma hitBoxes (b d Q : ℕ) (hd : 0 < d) (hQ : 0 < Q) :
    ∃ T : Finset (Fin b → Fin d), T.card ≤ Q^b * (b*d+1) ∧
      ∀ J : Fin b → Finset (Fin d), (∀ i, d ≤ Q*(J i).card) →
        ∃ v ∈ T, ∀ i, v i ∈ J i := by
  let q := Q^b
  let B := b*d
  let m := q*(B+1)
  let U := Fin b → Fin d
  let H := d^b
  have hU : Fintype.card U = H := by simp [U,H]
  let bad (J : Fin b → Finset (Fin d)) : Finset (Fin m → U) :=
    if ∀ i, d ≤ Q*(J i).card then
      Fintype.piFinset (fun _ => (Fintype.piFinset J)ᶜ) else ∅
  have hbad (J : Fin b → Finset (Fin d)) : 2^(B+1)*(bad J).card ≤ H^m := by
    by_cases hj : ∀ i, d ≤ Q*(J i).card
    · let box := Fintype.piFinset J
      have he : H ≤ q*box.card := by
        have h := Finset.prod_le_prod' (s := (univ : Finset (Fin b))) (fun i _ => hj i)
        simpa [box,H,q,Finset.prod_mul_distrib] using h
      have hadd : boxᶜ.card + box.card = H := by
        simpa only [← hU] using Finset.card_compl_add_card box
      have hh := halfMiss (a := boxᶜ.card) (e := box.card) (q := q) (pow_pos hQ _) (by omega)
      rw [hadd] at hh
      have hp := Nat.pow_le_pow_left hh (B+1)
      change 2^(B+1)*(if ∀ i, d ≤ Q*(J i).card then _ else (∅ : Finset (Fin m → U))).card ≤ _
      rw [if_pos hj]
      simpa only [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,
        mul_pow,← pow_mul,m,box] using hp
    · simp [bad,hj]
  let allBad := (univ : Finset (Fin b → Finset (Fin d))).biUnion bad
  have hc : 2^(B+1)*allBad.card ≤ 2^B*H^m := by
    calc
      _ ≤ 2^(B+1)* ∑ J, (bad J).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ J, 2^(B+1)*(bad J).card := mul_sum ..
      _ ≤ ∑ _J : Fin b → Finset (Fin d), H^m := sum_le_sum fun J _ => hbad J
      _ = _ := by simp [B,← pow_mul,Nat.mul_comm]
  have hne : allBad ≠ univ := by
    intro h
    rw [h,card_univ,Fintype.card_fun,Fintype.card_fin,hU,pow_succ] at hc
    have hh : 0 < 2^B*H^m := by dsimp [H]; positivity
    nlinarith only [hc,hh]
  obtain ⟨s,hs⟩ := not_forall.mp (fun ha => hne (eq_univ_of_forall ha))
  refine ⟨univ.image s,(card_image_le.trans_eq (by simp [m,q,B])),?_⟩
  intro J hj
  by_contra! hn
  apply hs
  apply mem_biUnion.mpr ⟨J,mem_univ _,?_⟩
  unfold bad
  rw [if_pos hj]
  apply Fintype.mem_piFinset.mpr
  intro i
  apply mem_compl.mpr
  intro hi
  obtain ⟨j,hj'⟩ := hn (s i) (mem_image_of_mem _ (mem_univ _))
  exact hj' (Fintype.mem_piFinset.mp hi j)

private lemma lower {n k : ℕ} (hk : 0 < k) (M : Finset (Equiv.Perm (Fin n)))
    (h : ∀ a : Equiv.Perm (Fin n), ∃ g ∈ M,
      k ≤ (univ.filter (fun i => a (g i) = i)).card) : n ≤ 2*M.card := by
  by_contra! hm
  let allowed (i : Fin n) := (M.image fun g => g i)ᶜ
  have hall (I : Finset (Fin n)) : I.card ≤ (I.biUnion allowed).card := by
    by_cases he : I = ∅
    · simp [he]
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    by_cases hsmall : I.card ≤ n - M.card
    · have ht := card_le_card (subset_biUnion_of_mem allowed hi)
      have hc := card_compl_add_card (M.image fun g => g i)
      simp only [Fintype.card_fin] at hc
      change (M.image fun g => g i)ᶜ.card ≤ _ at ht
      have := card_image_le (s := M) (f := fun g => g i)
      omega
    · suffices heq : I.biUnion allowed = univ by simpa [heq] using card_le_univ I
      apply eq_univ_of_forall
      intro j
      by_contra! hj
      have hsub : I ⊆ M.image (fun g => g.symm j) := by
        intro a ha
        have hnot : j ∉ allowed a := fun hmem => hj (mem_biUnion.mpr ⟨a,ha,hmem⟩)
        have hin : j ∈ M.image (fun g => g a) := by simpa [allowed] using hnot
        obtain ⟨g,hg,rfl⟩ := mem_image.mp hin
        exact mem_image.mpr ⟨g,hg,g.symm_apply_apply a⟩
      have hl := (card_le_card hsub).trans card_image_le
      omega
  obtain ⟨p,hinj,hp⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' allowed).mp hall
  let e := Equiv.ofBijective p ((Finite.injective_iff_bijective).mp hinj)
  obtain ⟨g,hg,hcard⟩ := h e.symm
  have hz : (univ.filter fun i => e.symm (g i) = i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have he := (mem_filter.mp hi).2
    have he' : g i = p i := e.symm_apply_eq.mp he
    exact (mem_compl.mp (hp i)) (mem_image.mpr ⟨g,hg,he'⟩)
  rw [hz,card_empty] at hcard
  omega



private abbrev Pts (b d r : ℕ) := (Fin b × Fin d) ⊕ Fin r
private noncomputable def rows {b d r : ℕ} (I : Finset (Fin b)) : Finset (Pts b d r) :=
  (I ×ˢ (univ : Finset (Fin d))).map Function.Embedding.inl

private lemma in_row {b d r : ℕ} (I : Finset (Fin b)) (i : Fin b) (x : Fin d) :
    (Sum.inl (i,x) : Pts b d r) ∈ rows I ↔ i ∈ I := by
  change Function.Embedding.inl (i,x) ∈ _ ↔ _
  simp [rows]

private lemma out_row {b d r : ℕ} (I : Finset (Fin b)) (a : Fin r) :
    (Sum.inr a : Pts b d r) ∉ rows I := by simp [rows,Finset.mem_map]

private lemma rows_card {b d r : ℕ} (I : Finset (Fin b)) :
    (rows (d := d) (r := r) I).card = I.card*d := by simp [rows]

private noncomputable def cell {b d r : ℕ} (p : Equiv.Perm (Pts b d r))
    (i j : Fin b) := (rows {i}).filter fun z => p z ∈ rows {j}

private lemma heavyMatching {b d r : ℕ} (hb : 0 < b) (hr : 2*r < d)
    (p : Equiv.Perm (Pts b d r)) : ∃ σ : Equiv.Perm (Fin b), ∀ i,
      d ≤ 2*b^2*(cell p i (σ i)).card := by
  let F := 2*b^2
  let good (i : Fin b) := univ.filter fun j => d ≤ F*(cell p i j).card
  let light (ij : Fin b × Fin b) : Finset (Pts b d r) :=
    if d ≤ F*(cell p ij.1 ij.2).card then ∅ else cell p ij.1 ij.2
  let L := univ.biUnion light
  have hlight (ij : Fin b × Fin b) : F*(light ij).card ≤ d := by
    by_cases h : d ≤ F*(cell p ij.1 ij.2).card <;> simp [light,h] <;> omega
  have hL : 2*L.card ≤ d := by
    have ht : F*L.card ≤ b^2*d := calc
      _ ≤ F*∑ ij, (light ij).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ ij, F*(light ij).card := mul_sum ..
      _ ≤ ∑ _ij : Fin b × Fin b, d := sum_le_sum fun ij _ => hlight ij
      _ = _ := by simp [pow_two]
    change 2*b^2*L.card ≤ b^2*d at ht
    rw [show 2*b^2*L.card = b^2*(2*L.card) by ring] at ht
    exact Nat.le_of_mul_le_mul_left ht (pow_pos hb _)
  let tail : Finset (Pts b d r) := (univ : Finset (Fin r)).map Function.Embedding.inr
  have hall (I : Finset (Fin b)) : I.card ≤ (I.biUnion good).card := by
    let J := I.biUnion good
    have hsub : rows (d := d) (r := r) I ⊆
        ((rows J ∪ tail).map p.symm.toEmbedding) ∪ L := by
      intro z hz
      rcases z with ⟨i,x⟩|a
      · have hi := (in_row I i x).mp hz
        cases hp : p (.inl (i,x)) with
        | inr a =>
          apply mem_union_left
          apply mem_map.mpr ⟨.inr a,mem_union_right _ (mem_map.mpr ⟨a,mem_univ _,rfl⟩),?_⟩
          exact p.symm_apply_eq.mpr hp.symm
        | inl y =>
          rcases y with ⟨j,y⟩
          by_cases hj : j ∈ J
          · apply mem_union_left
            apply mem_map.mpr ⟨.inl (j,y),mem_union_left _ ((in_row J j y).mpr hj),?_⟩
            exact p.symm_apply_eq.mpr hp.symm
          · have hbad : ¬ d ≤ F*(cell p i j).card :=
              fun h => hj (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
            apply mem_union_right
            apply mem_biUnion.mpr ⟨(i,j),mem_univ _,?_⟩
            change Sum.inl (i,x) ∈ (if d ≤ F*(cell p i j).card then ∅ else cell p i j)
            rw [if_neg hbad]
            simp [cell,hp,in_row]
      · exact (out_row I a hz).elim
    have h := card_le_card hsub
    have h' := card_union_le ((rows J ∪ tail).map p.symm.toEmbedding) L
    have h'' := card_union_le (rows J) tail
    simp only [rows_card,card_map,tail,card_univ,Fintype.card_fin] at h h' h''
    by_contra! hn
    have hprod := Nat.mul_le_mul_right d (show J.card+1 ≤ I.card from hn)
    rw [Nat.add_mul,one_mul] at hprod
    omega
  obtain ⟨f,hf,hgood⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' good).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),fun i => (mem_filter.mp (hgood i)).2⟩

private def mkTpl {b d r : ℕ} [NeZero d] (σ : Equiv.Perm (Fin b))
    (s : Fin b → Fin d) : Equiv.Perm (Pts b d r) :=
  Equiv.sumCongr (Equiv.prodShear σ fun i => Equiv.addRight (s i)) (Equiv.refl _)

private def coord {b d r : ℕ} [NeZero d] : Pts b d r → Fin d := Sum.elim Prod.snd (fun _ => 0)
private def shift {b d r : ℕ} [NeZero d] (p : Equiv.Perm (Pts b d r)) (z : Pts b d r) :=
  coord (p z) - coord z

private lemma matchPoint {b d r : ℕ} [NeZero d] (p : Equiv.Perm (Pts b d r))
    (σ : Equiv.Perm (Fin b)) (s : Fin b → Fin d) {i : Fin b} {z : Pts b d r}
    (h : z ∈ cell p i (σ i)) (hs : shift p z = s i) : mkTpl σ s z = p z := by
  obtain ⟨hz,hw⟩ := mem_filter.mp h
  rcases z with ⟨j,x⟩|a
  · have hji : j=i := by simpa [in_row] using hz
    subst j
    cases hp : p (.inl (i,x)) with
    | inr a => rw [hp] at hw; exact (out_row _ _ hw).elim
    | inl y =>
      rcases y with ⟨j,y⟩
      rw [hp] at hw
      have hj : j=σ i := by simpa [in_row] using hw
      subst j
      change Sum.inl (σ i,x+s i) = Sum.inl (σ i,y)
      unfold shift at hs
      rw [hp] at hs
      change y-x = s i at hs
      rw [← hs,add_sub_cancel]
  · exact (out_row _ _ hz).elim


private lemma rowIndex {b d r : ℕ} (p : Equiv.Perm (Pts b d r)) {i j : Fin b}
    {z : Pts b d r} (hz : z ∈ cell p i j) : ∃ x : Fin d, z = .inl (i,x) := by
  have h := (mem_filter.mp hz).1
  rcases z with ⟨l,x⟩|a
  · have hl : l=i := by simpa [in_row] using h
    exact ⟨x,by rw [hl]⟩
  · exact (out_row _ _ h).elim

private lemma upperBlocks {k d r : ℕ} (hk : 0 < k) (hr : 2*r < d) :
    let Q := 2*k^2*k
    ∃ M : Finset (Equiv.Perm (Pts k d r)),
      M.card ≤ k.factorial*(Q^k*(k*d+1)+d) ∧
      ∀ p : Equiv.Perm (Pts k d r), ∃ g ∈ M,
        k ≤ (univ.filter fun z => g z = p z).card := by
  dsimp only
  let Q := 2*k^2*k
  have hd : 0 < d := by omega
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨T,ht,hit⟩ := hitBoxes k d Q hd (by dsimp [Q]; positivity)
  let consts : Finset (Fin k → Fin d) := univ.image fun v => fun _ => v
  let U := T ∪ consts
  let make (st : Equiv.Perm (Fin k) × (Fin k → Fin d)) : Equiv.Perm (Pts k d r) := mkTpl st.1 st.2
  let M := (univ ×ˢ U).image make
  have makeMem (σ : Equiv.Perm (Fin k)) {s : Fin k → Fin d} (hs : s ∈ U) :
      mkTpl (r := r) σ s ∈ M := mem_image.mpr ⟨(σ,s),mem_product.mpr ⟨mem_univ _,hs⟩,rfl⟩
  refine ⟨M,?_,?_⟩
  · have hc : consts.card ≤ d := card_image_le.trans_eq (by simp)
    have hu := card_union_le T consts
    calc
      M.card ≤ (univ ×ˢ U).card := card_image_le
      _ = k.factorial*U.card := by simp [Fintype.card_perm]
      _ ≤ _ := Nat.mul_le_mul_left _ (show U.card ≤ Q^k*(k*d+1)+d by dsimp [U]; omega)
  intro p
  by_cases many : ∃ (i j : Fin k) (u : Fin d),
      k ≤ ((cell p i j).filter fun z => shift p z = u).card
  · obtain ⟨i,j,u,hu⟩ := many
    let σ := Equiv.swap i j
    let s : Fin k → Fin d := fun _ => u
    have hσ : σ i = j := Equiv.swap_apply_left ..
    refine ⟨mkTpl σ s,makeMem σ (mem_union_right _ (mem_image_of_mem _ (mem_univ u))),hu.trans (card_le_card ?_)⟩
    intro z hz
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_univ _,matchPoint p σ s (hσ ▸ h1) h2⟩
  · obtain ⟨σ,hσ⟩ := heavyMatching hk hr p
    let J (i : Fin k) := (cell p i (σ i)).image (shift p)
    have hj (i : Fin k) : d ≤ Q*(J i).card := by
      have hf : (cell p i (σ i)).card ≤ k*(J i).card :=
        card_le_mul_card_image _ _ fun u _ => le_of_lt (lt_of_not_ge (fun h => many ⟨i,σ i,u,h⟩))
      calc
        d ≤ (2*k^2)*(cell p i (σ i)).card := hσ i
        _ ≤ (2*k^2)*(k*(J i).card) := Nat.mul_le_mul_left (2*k^2) hf
        _ = Q*(J i).card := by dsimp [Q]; ring
    obtain ⟨s,hs,hsJ⟩ := hit J hj
    refine ⟨mkTpl σ s,makeMem σ (mem_union_left _ hs),?_⟩
    have he (i : Fin k) : ∃ z ∈ cell p i (σ i), shift p z = s i := mem_image.mp (hsJ i)
    choose z hz hshift using he
    have hi : Function.Injective z := by
      intro i j h
      obtain ⟨x,hx⟩ := rowIndex p (hz i)
      obtain ⟨y,hy⟩ := rowIndex p (hz j)
      rw [hx,hy] at h
      exact congrArg Prod.fst (Sum.inl.inj h)
    have hc := card_le_card (show univ.image z ⊆ (univ.filter fun w => mkTpl σ s w = p w) by
      intro w hw
      obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      exact mem_filter.mpr ⟨mem_univ _,matchPoint p σ s (hz i) (hshift i)⟩)
    simpa [card_image_of_injective _ hi] using hc

end FixedPointCovers

open FixedPointCovers in
theorem OMA.solution : type_of% @OMA.S_mo_297131.main := by
  intro k
  by_cases hk : k = 0
  · subst k
    refine ⟨1,by decide,0,fun n _ => ⟨?_,?_⟩⟩
    · intro M h
      obtain ⟨g,hg,_⟩ := h (Equiv.refl _)
      simpa using card_pos.mpr (show M.Nonempty from ⟨g,hg⟩)
    · exact ⟨{Equiv.refl _},fun _ => ⟨_,mem_singleton_self _,Nat.zero_le _⟩,by simp⟩
  have hk' : 0 < k := Nat.pos_of_ne_zero hk
  let Q := 2*k^2*k
  let C := 2+k.factorial*(2*Q^k+1)
  refine ⟨C,by dsimp [C]; omega,k*(2*k+1),?_⟩
  intro n hn
  simp only [if_neg hk]
  constructor
  · intro M h
    exact (lower hk' M h).trans (Nat.mul_le_mul_right _ (by dsimp [C]; omega))
  · let d := n/k
    let r := n%k
    have hsplit : k*d+r=n := Nat.div_add_mod n k
    have hr : r < k := Nat.mod_lt _ hk'
    have hd : 2*k+1 ≤ d := (Nat.le_div_iff_mul_le hk').mpr (by simpa [Nat.mul_comm] using hn)
    obtain ⟨M,hM,hcov⟩ := upperBlocks (k := k) (d := d) (r := r) hk' (by omega)
    let e : Pts k d r ≃ Fin n := Fintype.equivOfCardEq (by simp [Pts,Fintype.card_sum,hsplit])
    refine ⟨M.image e.permCongr,?_,?_⟩
    · intro a
      let p := (e.permCongr.symm a.symm)
      obtain ⟨g,hg,hs⟩ := hcov p
      refine ⟨_,mem_image_of_mem _ hg,hs.trans ?_⟩
      let L := univ.filter fun z => g z = p z
      have hsub : L.map e.toEmbedding ⊆ univ.filter (fun i => a (e.permCongr g i) = i) := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
        have h := (mem_filter.mp hx).2
        apply mem_filter.mpr ⟨mem_univ _,?_⟩
        change a (e.permCongr g (e x)) = e x
        simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply,h]
        simp [p]
      simpa only [card_map] using card_le_card hsub
    · apply card_image_le.trans (hM.trans ?_)
      have hn' : 1 ≤ n := by nlinarith [Nat.mul_le_mul_right d (show 1 ≤ k from hk')]
      have hd' : d ≤ n := by nlinarith [Nat.mul_le_mul_right d (show 1 ≤ k from hk')]
      have hn2 : k*d+1 ≤ 2*n := by omega
      have hm := Nat.mul_le_mul_left (Q^k) hn2
      have hinner : Q^k*(k*d+1)+d ≤ (2*Q^k+1)*n := by nlinarith only [hm,hd']
      have hh := Nat.mul_le_mul_left k.factorial hinner
      dsimp [C,Q] at *
      nlinarith only [hh,Nat.zero_le n]
