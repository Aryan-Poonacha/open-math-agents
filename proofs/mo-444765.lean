import OMAStatements.S_mo_444765

namespace OMA.RademacherProducts

open OMA.S_mo_444765 Finset Filter Real
open scoped Topology

private noncomputable def term (n i : ℕ) (q : ℝ) : ℝ :=
  (n.choose i : ℝ) * q^i * (1-q)^(n-i)

private lemma term_nonneg {n i : ℕ} {q : ℝ} (hq : q ∈ Set.Icc 0 1) : 0 ≤ term n i q := by
  unfold term
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.1 _)) (pow_nonneg (sub_nonneg.mpr hq.2) _)

private lemma sum_term (n : ℕ) (q : ℝ) : ∑ i ∈ range (n+1), term n i q = 1 := by
  have h := add_pow q (1-q) n
  rw [show q+(1-q) = 1 by ring,one_pow] at h
  rw [h]
  apply sum_congr rfl
  intro i _
  unfold term
  ring

private lemma term_step (n i : ℕ) (hi : i < n) (q : ℝ) :
    term n (i+1) q * (((i:ℝ)+1)*(1-q)) =
    term n i q * (((n:ℝ)-i)*q) := by
  have h : (n.choose (i+1) : ℝ) * (i+1) = (n.choose i : ℝ) * (n-i : ℝ) := by
    rw [← Nat.cast_sub hi.le]
    exact_mod_cast Nat.choose_succ_right_eq n i
  have hi' : n-i = n-(i+1)+1 := by omega
  unfold term
  rw [hi',pow_succ (1-q),pow_succ q]
  linear_combination q^i * (1-q)^(n-(i+1)) * q * (1-q) * h

private lemma is_mode (n m : ℕ) (hn : 0 < n) (hm0 : 0 < m) (hmn : m < n) :
    ∀ i ≤ n, term n i ((m:ℝ)/n) ≤ term n m ((m:ℝ)/n) := by
  let q : ℝ := m/n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmn' : (m:ℝ) < n := by exact_mod_cast hmn
  have hq : 0 < q := div_pos hm' hn'
  have hq' : q < 1 := (div_lt_one hn').mpr hmn'
  have hqn : q*n = m := div_mul_cancel₀ _ hn'.ne'
  have up (i : ℕ) (hi : i < m) : term n i q ≤ term n (i+1) q := by
    have hi' : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
    have hj : ((i:ℝ)+1)*(1-q) ≤ ((n:ℝ)-i)*q := by nlinarith
    apply le_of_mul_le_mul_right (a := ((i:ℝ)+1)*(1-q))
    · rw [term_step _ _ (hi.trans hmn) q]
      exact mul_le_mul_of_nonneg_left hj (term_nonneg ⟨hq.le,hq'.le⟩)
    · positivity
  have down (i : ℕ) (hi : m ≤ i) (hin : i < n) : term n (i+1) q ≤ term n i q := by
    have hi' : (m:ℝ) ≤ i := by exact_mod_cast hi
    have hj : ((n:ℝ)-i)*q ≤ ((i:ℝ)+1)*(1-q) := by nlinarith
    apply le_of_mul_le_mul_right (a := ((i:ℝ)+1)*(1-q))
    · rw [term_step _ _ hin q]
      exact mul_le_mul_of_nonneg_left hj (term_nonneg ⟨hq.le,hq'.le⟩)
    · positivity
  intro i hi
  rcases le_total i m with h | h
  · have chain (j : ℕ) (hij : i≤j) : j ≤ m → term n i q ≤ term n j q := by
      induction j,hij using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j hj ih => exact fun hjm => (ih (by omega)).trans (up j (by omega))
    exact chain _ h le_rfl
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (down j hj (by omega)).trans (ih (by omega))

private noncomputable def rootWeight (t : ℝ) := Real.exp (-J t)

private lemma root_pos (t : ℝ) : 0 < rootWeight t := exp_pos _

private lemma root_eq (t : ℝ) : rootWeight t = Real.exp (binEntropy ((1+t)/2)) / 2 := by
  unfold rootWeight J
  rw [neg_sub,exp_sub,exp_log (by norm_num : (0:ℝ)<2)]

private lemma term_at_mode (n m : ℕ) (hn : 0 < n) (hm : m ≤ n) (hm0 : 0 < m) (hmn : m < n) :
    term n m ((m:ℝ)/n) * rootWeight (2*m/n-1)^n = (n.choose m:ℝ)/2^n := by
  let q : ℝ := m/n
  have hn' : (0 : ℝ)<n := by exact_mod_cast hn
  have hq : 0<q := div_pos (by exact_mod_cast hm0) hn'
  have hq' : q<1 := (div_lt_one hn').mpr (by exact_mod_cast hmn)
  have hqn : (n:ℝ)*q = m := by dsimp [q]; field_simp
  have hnq : (n:ℝ)*(1-q) = (n-m : ℕ) := by rw [Nat.cast_sub hm]; linarith
  rw [root_eq,show (1+(2*(m:ℝ)/n-1))/2=q by dsimp [q]; ring, div_pow]
  have hex : Real.exp (binEntropy q)^n = (q^m * (1-q)^(n-m))⁻¹ := by
    rw [← exp_nat_mul]
    have h : (n:ℝ)*binEntropy q = -((m:ℝ)*log q + ((n-m : ℕ):ℝ)*log (1-q)) := by
      simp only [binEntropy, log_inv]
      linear_combination -log q*hqn - log (1-q)*hnq
    rw [h,exp_neg,exp_add,exp_nat_mul,exp_nat_mul,exp_log hq,exp_log (sub_pos.mpr hq')]
  rw [hex]
  change (n.choose m:ℝ) * q^m * (1-q)^(n-m) * _ = _
  field_simp [ne_of_gt hq,ne_of_gt (sub_pos.mpr hq')]

private lemma mass_bounds (n : ℕ) (hn : 0<n) (m : Fin (n+1)) :
    mass n m ≤ rootWeight (mean n m)^n ∧ rootWeight (mean n m)^n ≤ (n+1:ℝ)*mass n m := by
  have hm : m.val ≤ n := by omega
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  by_cases hz : m.val=0
  · simp [mass,mean,hz,root_eq,one_div,inv_pow]
  by_cases htop : m.val=n
  · have h : 2*(n:ℝ)/n-1 = 1 := by field_simp; ring
    simp [mass,mean,htop,h,root_eq,one_div,inv_pow]
  let q : ℝ := m.val/n
  have hq : q ∈ Set.Icc 0 1 := ⟨by dsimp [q]; positivity,(div_le_one hn').mpr (by exact_mod_cast hm)⟩
  have hlo : term n m.val q ≤ 1 := by
    rw [← sum_term n q]
    exact single_le_sum (f := fun i => term n i q) (fun i _ => term_nonneg hq) (mem_range.mpr m.isLt)
  have hhi : 1 ≤ (n+1:ℝ)*term n m.val q := by
    calc
      1 = ∑ i ∈ range (n+1), term n i q := (sum_term _ _).symm
      _ ≤ ∑ _i ∈ range (n+1), term n m.val q := sum_le_sum fun i hi =>
        is_mode n m.val hn (by omega) (by omega) i (by simpa using hi)
      _ = _ := by simp
  have h := term_at_mode n m.val hn hm (by omega) (by omega)
  change term n m.val q * rootWeight (mean n m)^n = mass n m at h
  have hw := (root_pos (mean n m)).le
  constructor
  · rw [← h]
    exact mul_le_of_le_one_left (pow_nonneg hw _) hlo
  · rw [← h,← mul_assoc]
    exact le_mul_of_one_le_left (pow_nonneg hw _) hhi

private lemma J_abs (t : ℝ) : J |t| = J t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht]
    unfold J
    rw [show (1 + -t)/2 = 1-(1+t)/2 by ring, binEntropy_one_sub]

private lemma prod_root {k : ℕ} (u : Fin k → ℝ) :
    (∏ i, rootWeight (u i)) = exp (-(∑ i, J (u i))) := by
  simp [rootWeight,exp_sum,exp_neg]

private lemma product_cost {k : ℕ} (hk : 0 < k) (u : Fin k → ℝ) (hu : ∀ i, |u i| ≤ 1) :
    (∏ i, rootWeight (u i)) ≤ weight k (∏ i, u i) := by
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  let gm : ℝ := (∏ i, |u i|) ^ (k:ℝ)⁻¹
  let am : ℝ := (∑ i, |u i|)/k
  have hg : gm ≤ am := by
    simpa [gm,am] using Real.geom_mean_le_arith_mean (univ : Finset (Fin k)) (fun _ => (1:ℝ)) (fun i => |u i|)
      (by simp) (by simpa using hk') (by intros; positivity)
  have hg0 : 0 ≤ gm := Real.rpow_nonneg (prod_nonneg fun _ _ => abs_nonneg _) _
  have ha1 : am ≤ 1 := by
    apply (div_le_one hk').mpr
    simpa using sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => hu i)
  let v (i : Fin k) := (1 + |u i|)/2
  have hsum : ∑ i : Fin k, (k:ℝ)⁻¹ = 1 := by simp [hk'.ne']
  have hj := strictConcave_binEntropy.concaveOn.le_map_sum (t := univ)
    (w := fun _ : Fin k => (k:ℝ)⁻¹) (p := v) (fun _ _ => inv_nonneg.mpr hk'.le) hsum
    (fun i _ => (show v i ∈ Set.Icc 0 1 from ⟨by dsimp [v]; positivity,by dsimp [v]; linarith [hu i]⟩))
  simp only [smul_eq_mul,← mul_sum] at hj
  have hav : (k:ℝ)⁻¹ * (∑ i, v i) = (1+am)/2 := by
    simp [v,am,← sum_div,sum_add_distrib]
    field_simp
  rw [hav] at hj
  have hanti := binEntropy_strictAntiOn.antitoneOn
    (show (1+gm)/2 ∈ Set.Icc 2⁻¹ 1 by constructor <;> linarith)
    (show (1+am)/2 ∈ Set.Icc 2⁻¹ 1 by constructor <;> linarith)
    (show (1+gm)/2 ≤ (1+am)/2 by linarith)
  have hb := hj.trans hanti
  have hb' : ∑ i, binEntropy (v i) ≤ (k:ℝ)*binEntropy ((1+gm)/2) := by
    calc ∑ i, binEntropy (v i) = (k:ℝ)*((k:ℝ)⁻¹ * ∑ i, binEntropy (v i)) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left hb hk'.le
  have hbound : |∏ i, u i| ≤ 1 := by
    rw [abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => hu i)
  rw [prod_root,weight,if_pos hbound,exp_le_exp,abs_prod,one_div]
  change -(∑ i, J (u i)) ≤ -(k:ℝ)*J gm
  simp_rw [← J_abs (u _)]
  simp only [J,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change -((k:ℝ)*log 2 - ∑ i, binEntropy (v i)) ≤ -(k:ℝ)*(log 2 - binEntropy ((1+gm)/2))
  linarith

private lemma attain {k : ℕ} (hk : 0<k) (x : ℝ) (hx : |x|≤1) :
    ∃ u : Fin k → ℝ, (∀ i, |u i|≤1) ∧ ∏ i,u i = x ∧ ∏ i,rootWeight (u i) = weight k x := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let g := |x| ^ (1 / ((l+1:ℕ):ℝ))
  have hg : 0 ≤ g := rpow_nonneg (abs_nonneg _) _
  have hg1 : g ≤ 1 := rpow_le_one (abs_nonneg _) hx (by positivity)
  have hpow : g ^ (l+1) = |x| := by
    dsimp [g]; rw [one_div]; exact rpow_inv_natCast_pow (abs_nonneg _) (by omega)
  let u : Fin (l+1) → ℝ := Fin.cons (if x < 0 then -g else g) (fun _ => g)
  have hu : ∀ i, |u i|=g := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [u,apply_ite abs,abs_of_nonneg hg]
    · simp [u,abs_of_nonneg hg]
  refine ⟨u,fun i => (hu i).le.trans hg1,?_,?_⟩
  · rw [Fin.prod_univ_succ]
    simp only [u,Fin.cons_zero,Fin.cons_succ,prod_const,card_univ,Fintype.card_fin]
    split_ifs with h
    · rw [neg_mul,mul_comm,← pow_succ,hpow,abs_of_neg h,neg_neg]
    · rw [mul_comm,← pow_succ,hpow,abs_of_nonneg (le_of_not_gt h)]
  · have hJ (i) : J (u i) = J g := by rw [← J_abs (u i),hu]
    rw [prod_root,weight,if_pos hx]
    simp [hJ,g]
    ring

private lemma mean_bounded {n : ℕ} (hn : 0<n) (m : Fin (n+1)) : |mean n m| ≤ 1 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have h : (m.val:ℝ)≤n := by exact_mod_cast (show m.val≤n by omega)
  rw [abs_le]
  unfold mean
  constructor
  · linarith [show 0≤2*(m.val:ℝ)/n by positivity]
  · have := (div_le_iff₀ hn').mpr (show 2*(m.val:ℝ) ≤ 2*n by linarith)
    linarith

private lemma mass_nonneg {n : ℕ} (m : Fin (n+1)) : 0 ≤ mass n m := by unfold mass; positivity

private lemma tuple_bounds {n k : ℕ} (hn : 0<n) (m : Fin k → Fin (n+1)) :
    (∏ i, mass n (m i)) ≤ (∏ i, rootWeight (mean n (m i))) ^ n ∧
    (∏ i, rootWeight (mean n (m i))) ^ n ≤ ((n:ℝ)+1)^k * ∏ i, mass n (m i) := by
  rw [← prod_pow]
  constructor
  · exact prod_le_prod (fun i _ => mass_nonneg _) (fun i _ => (mass_bounds _ hn _).1)
  · have h := prod_le_prod (s := (univ : Finset (Fin k)))
      (fun i _ => pow_nonneg (root_pos (mean n (m i))).le n) (fun i _ => (mass_bounds n hn (m i)).2)
    simpa [prod_mul_distrib] using h

private lemma absorb (k : ℕ) {a b : ℝ} (ha : 0≤a) (hab : a<b) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^k * a^n ≤ b^n := by
  have hb := ha.trans_lt hab
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one k (div_nonneg ha hb.le)
    ((div_lt_one hb).mpr hab)).const_mul ((2:ℝ)^k)
  have h' : ∀ᶠ n : ℕ in atTop, (2:ℝ)^k * ((n:ℝ)^k * (a/b)^n) < 1 :=
    h.eventually_lt_const (by simp)
  filter_upwards [h',eventually_ge_atTop (1:ℕ)] with n h₁ hn
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  apply (div_le_one (pow_pos hb n)).mp
  calc ((n:ℝ)+1)^k * a^n / b^n = ((n:ℝ)+1)^k * (a/b)^n := by rw [div_pow]; ring
       _ ≤ (2*n:ℝ)^k * (a/b)^n := by gcongr; linarith
       _ ≤ 1 := by rw [mul_pow,mul_assoc]; exact h₁.le

private noncomputable def rounded (u : ℝ) (hu : |u|≤1) (n : ℕ) : Fin (n+1) :=
  ⟨⌊((1+u)/2)*(n:ℝ)⌋₊,Nat.lt_succ_of_le <| Nat.floor_le_of_le <|
    mul_le_of_le_one_left (Nat.cast_nonneg n) (by linarith [(abs_le.mp hu).2])⟩

private lemma tendsto_mean (u : ℝ) (hu : |u|≤1) :
    Tendsto (fun n => mean n (rounded u hu n)) atTop (𝓝 u) := by
  let q : ℝ := (1+u)/2
  have hq : 0 ≤ q := by dsimp [q]; linarith [(abs_le.mp hu).1]
  have h := ((tendsto_nat_floor_mul_div_atTop hq).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
  have e : 2*q-1=u := by dsimp [q]; ring
  have h' := h.sub_const 1
  rw [e] at h'
  apply h'.congr
  intro n
  change 2*((⌊q*(n:ℝ)⌋₊ : ℝ)/n)-1 = 2*(⌊q*(n:ℝ)⌋₊ : ℝ)/n-1
  ring

private lemma upper {k : ℕ} (hk : 0<k) (F : Set ℝ) {a b : ℝ} (ha : 0≤a) (hab : a<b)
    (hF : ∀ x ∈ F, weight k x ≤ a) : ∀ᶠ n : ℕ in atTop, prob n k F ≤ b^n := by
  classical
  filter_upwards [absorb k ha hab,eventually_gt_atTop (0:ℕ)] with n h hn
  apply le_trans _ h
  unfold prob
  calc
    _ ≤ ∑ _m : Fin k → Fin (n+1), a^n := by
      apply sum_le_sum
      intro m _
      split_ifs with hm
      · apply (tuple_bounds hn m).1.trans
        apply pow_le_pow_left₀ (prod_nonneg fun i _ => (root_pos _).le)
        exact (product_cost hk _ (fun i => mean_bounded hn (m i))).trans (hF _ hm)
      · exact pow_nonneg ha n
    _ = _ := by simp

private lemma lower {k : ℕ} (hk : 0<k) (G : Set ℝ) (hG : IsOpen G) (x : ℝ) (hx : x∈G)
    {r : ℝ} (hr : 0<r) (hrw : r<weight k x) : ∀ᶠ n : ℕ in atTop, r^n ≤ prob n k G := by
  classical
  have hx' : |x|≤1 := by by_contra h; simp [weight,h] at hrw; linarith
  obtain ⟨u,hu,hprod,hweight⟩ := attain hk x hx'
  let counts (n : ℕ) (i : Fin k) := rounded (u i) (hu i) n
  let v (n : ℕ) (i : Fin k) := mean n (counts n i)
  have hlim (i) : Tendsto (fun n => v n i) atTop (𝓝 (u i)) := tendsto_mean _ _
  have hhit : ∀ᶠ n in atTop, (∏ i,v n i) ∈ G :=
    (tendsto_finsetProd univ (fun i _ => hlim i)) (hG.mem_nhds (hprod.symm ▸ hx))
  have hwc : Continuous rootWeight := by unfold rootWeight J; fun_prop
  obtain ⟨s,hrs,hsw⟩ := exists_between hrw
  have hnear : ∀ᶠ n in atTop, s < ∏ i,rootWeight (v n i) := by
    apply (tendsto_finsetProd univ (fun i _ => hwc.continuousAt.tendsto.comp (hlim i))).eventually_const_lt
    rwa [hweight]
  filter_upwards [hhit,hnear,absorb k hr.le hrs,eventually_gt_atTop (0:ℕ)] with n hin hnear habs hn
  have hpow := pow_le_pow_left₀ (hr.trans hrs).le hnear.le n
  have hmul := habs.trans (hpow.trans (tuple_bounds hn (counts n)).2)
  have hsingle : ∏ i,mass n (counts n i) ≤ prob n k G := by
    unfold prob
    have h := single_le_sum (f := fun m : Fin k → Fin (n+1) =>
        if (∏ i,mean n (m i)) ∈ G then ∏ i,mass n (m i) else 0)
      (fun m _ => by split_ifs; exact prod_nonneg (fun _ _ => mass_nonneg _); exact le_rfl) (mem_univ (counts n))
    simpa only [show (∏ i,mean n (counts n i)) ∈ G from hin,if_true] using h
  exact (le_of_mul_le_mul_left hmul (by positivity)).trans hsingle

private lemma compact_levels (k : ℕ) (c : ℝ) (hc : 0 < c) : IsCompact {x | c ≤ weight k x} := by
  let f (x : ℝ) := exp (-(k:ℝ) * J (|x| ^ (1/(k:ℝ))))
  have hcont : Continuous f := by
    unfold f J
    apply Real.continuous_exp.comp
    apply continuous_const.mul
    apply continuous_const.sub
    apply binEntropy_continuous.comp
    exact (continuous_const.add (continuous_abs.rpow_const fun _ => Or.inr (by positivity))).div_const 2
  have he : {x | c ≤ weight k x} = Set.Icc (-1 : ℝ) 1 ∩ {x | c ≤ f x} := by
    ext x
    by_cases hx : |x|≤1
    · simp [weight,hx,f,(abs_le.mp hx).1,(abs_le.mp hx).2]
    · simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_Icc,weight,if_neg hx,not_le.mpr hc]
      exact iff_false_intro (fun H => hx (abs_le.mpr H.1)) |>.symm
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_le continuous_const hcont)

end OMA.RademacherProducts

open OMA.RademacherProducts in
theorem OMA.solution : type_of% @OMA.S_mo_444765.main := by
  intro k hk
  exact ⟨compact_levels k,fun G hG x hx r hr hrw => lower hk G hG x hx hr hrw,
    fun F _ a b ha hab hF => upper hk F ha hab hF⟩
