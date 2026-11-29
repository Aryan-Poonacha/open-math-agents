import OMAStatements.S_mo_285791

open Finset Filter
open scoped Topology

private lemma count_packing {d N c k : ℕ} (hd : 0 < d) (hc : 0 < c) (hk : 0 < k) (hdk : d ≤ k*k)
    (p : Fin N → Fin d → ℝ) (hp : ∀ a, Antitone (p a) ∧ (∀ i, 0 ≤ p a i) ∧ ∑ i, p a i = 1)
    (sep : ∀ a b, a ≠ b → 1/(c:ℝ) < ∑ i, |p a i - p b i|) :
    N ≤ (c*d+1) ^ (k + (c*k+1)) := by
  classical
  let L : ℕ := c*d
  have hL : 0 < (L:ℝ) := by exact_mod_cast Nat.mul_pos hc hd
  let q (a : Fin N) (i : Fin d) := ⌊(L:ℝ) * p a i⌋₊
  have lo (a i) : (q a i : ℝ) ≤ L * p a i := Nat.floor_le (mul_nonneg hL.le ((hp a).2.1 i))
  have up (a i) : (L:ℝ) * p a i < q a i + 1 := Nat.lt_floor_add_one _
  have mono (a) : Antitone (q a) := fun i j h => Nat.floor_mono (mul_le_mul_of_nonneg_left ((hp a).1 h) hL.le)
  have mass (a) : ∑ i, q a i ≤ L := by
    have h := sum_le_sum (s:=univ) (fun i _ => lo a i)
    rw [← mul_sum,(hp a).2.2,mul_one] at h
    exact_mod_cast h
  have individual (a i) : q a i ≤ L :=
    (single_le_sum (fun j _ => Nat.zero_le (q a j)) (mem_univ i)).trans (mass a)
  have tail (a i) (hi : k ≤ i.val) : q a i ≤ c*k := by
    have h₁ := sum_le_sum (s:=Iic i) (f:=fun _ => q a i) (g:=q a) (fun j hj => mono a (mem_Iic.mp hj))
    have h₂ := sum_le_univ_sum_of_nonneg (s:=Iic i) (f:=q a) (fun j => Nat.zero_le _)
    have h₃ := (h₁.trans h₂).trans (mass a)
    simp only [sum_const,nsmul_eq_mul,Fin.card_Iic] at h₃
    have h₄ : k * q a i ≤ c * (k*k) := (Nat.mul_le_mul_right _ (by omega : k ≤ i.val+1)).trans
      (h₃.trans (Nat.mul_le_mul_left c hdk))
    exact Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h₄ : k * q a i ≤ k*(c*k)) hk
  let cut (a : Fin N) (j : ℕ) := univ.filter (fun i => j ≤ q a i)
  have dL : d ≤ L := by dsimp [L]; simpa using Nat.mul_le_mul_right d hc
  let hdCode (a : Fin N) (i : Fin k) : Fin (L+1) :=
    if h : i.val < d then ⟨q a ⟨i.val,h⟩,Nat.lt_succ_of_le (individual _ _)⟩ else 0
  let tlCode (a : Fin N) (j : Fin (c*k+1)) : Fin (L+1) :=
    ⟨(cut a j.val).card,Nat.lt_succ_of_le ((by simpa [cut] using (card_filter_le univ (fun i => j.val ≤ q a i)) : (cut a j.val).card ≤ d).trans dL)⟩
  let enc (a : Fin N) := (hdCode a,tlCode a)
  have inj : Function.Injective enc := by
    intro a b he
    have hh := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    have tail_le (x y : Fin N) (hy : tlCode x = tlCode y) (i : Fin d) (hi : k ≤ i.val) : q x i ≤ q y i := by
      by_contra! hxy
      let j : Fin (c*k+1) := ⟨q x i,Nat.lt_succ_of_le (tail x i hi)⟩
      have hc' := congrArg Fin.val (congrFun hy j)
      change (cut x j.val).card = (cut y j.val).card at hc'
      have sub : cut y j.val ⊆ cut x j.val := by
        intro t h
        have hyt := (mem_filter.mp h).2
        have hti : t ≤ i := by
          by_contra! ht
          exact hxy.not_ge ((hyt.trans (mono y ht.le)) : q x i ≤ q y i)
        exact mem_filter.mpr ⟨mem_univ _,mono x hti⟩
      have eq := eq_of_subset_of_card_le sub hc'.le
      have hm : i ∈ cut x j.val := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
      rw [← eq] at hm
      exact hxy.not_ge (mem_filter.mp hm).2
    have qall (i : Fin d) : q a i = q b i := by
      by_cases hi : i.val < k
      · have eq := congrArg Fin.val (congrFun (show hdCode a = hdCode b from hh) ⟨i.val,hi⟩)
        simpa [hdCode,i.isLt] using eq
      · exact le_antisymm (tail_le a b ht i (by omega)) (tail_le b a ht.symm i (by omega))
    by_contra hab
    have dist (i : Fin d) : |p a i - p b i| ≤ 1 / (L:ℝ) := by
      rw [abs_le]
      have la := lo a i
      have lb := lo b i
      have ua := up a i
      have ub := up b i
      rw [qall i] at la ua
      constructor
      · rw [← neg_div,div_le_iff₀ hL]; nlinarith
      · rw [le_div_iff₀ hL]; nlinarith
    have total := sum_le_sum (s:=univ) (fun i _ => dist i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
    have quot : (d:ℝ) * (1 / (L:ℝ)) = 1 / (c:ℝ) := by
      dsimp [L]; push_cast; field_simp
    rw [quot] at total
    exact (sep a b hab).not_ge total
  have h := Fintype.card_le_of_injective enc inj
  simpa [Fintype.card_prod,Fintype.card_fun,pow_add,L] using h
theorem OMA.solution : type_of% @OMA.S_mo_285791.main := by
  intro ε hε
  rintro ⟨t,ht,hbig⟩
  obtain ⟨c,hc'⟩ := exists_nat_gt (1/ε)
  have hcR : 0 < (c:ℝ) := (by positivity : 0 < 1/ε).trans hc'
  have hc : 0 < c := by exact_mod_cast hcR
  have hce : 1/(c:ℝ) ≤ ε := (div_le_iff₀ hcR).mpr (by linarith [(div_lt_iff₀ hε).mp hc'])
  let A : ℝ := 2*c+4
  have hA : 0 < A := by dsimp [A]; positivity
  let δ := t/(4*A)
  have hδ : 0 < δ := div_pos ht (by positivity)
  have small := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound hδ
  obtain ⟨D,hD⟩ := eventually_atTop.mp small
  obtain ⟨d,N,p,hd,hN,hp,hsep⟩ := hbig (max D (c+1))
  have hd' : 0 < d := by omega
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd'
  have hlog : Real.log d ≤ δ * Real.sqrt d := by
    have h := hD d (by omega)
    change ‖Real.log d‖ ≤ δ * ‖(d:ℝ)^(1/(2:ℝ))‖ at h
    rwa [← Real.sqrt_eq_rpow,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hd1),Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at h
  let k := d.sqrt+1
  have hbound := count_packing hd' hc (by dsimp [k]; omega : 0 < k) (Nat.lt_succ_sqrt d).le p hp
    (fun a b h => hce.trans_lt (hsep a b h))
  have hdR : 0 ≤ (d:ℝ) := by positivity
  have hsone : 1 ≤ Real.sqrt d := (Real.one_le_sqrt).mpr hd1
  have hs : (d.sqrt:ℝ) ≤ Real.sqrt d := (Real.le_sqrt (by positivity) hdR).mpr (by exact_mod_cast Nat.sqrt_le' d)
  have hexp : ((k+(c*k+1):ℕ):ℝ) ≤ A * Real.sqrt d := by
    dsimp [k,A]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left hs hcR.le,mul_le_mul_of_nonneg_left hsone hcR.le]
  have hc1 : (c:ℝ)+1 ≤ d := by exact_mod_cast (by omega : c+1 ≤ d)
  have hcd : 0 < (c:ℝ)*d+1 := by positivity
  have hb : Real.log ((c:ℝ)*d+1) ≤ 2 * Real.log d := by
    calc
      _ ≤ Real.log ((d:ℝ)*d) := Real.log_le_log hcd (by nlinarith [mul_le_mul_of_nonneg_right hc1 hdR])
      _ = _ := by rw [Real.log_mul (by positivity) (by positivity)]; ring
  have hNreal : Real.exp (t*d) ≤ ((c:ℝ)*d+1) ^ (k+(c*k+1)) := by
    exact hN.trans (by exact_mod_cast hbound)
  have hl := Real.log_le_log (Real.exp_pos _) hNreal
  rw [Real.log_exp,Real.log_pow] at hl
  have hp' := mul_le_mul hexp (hb.trans (mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 2)))
    (Real.log_nonneg (by nlinarith : (1:ℝ) ≤ c*d + 1)) (mul_nonneg hA.le (Real.sqrt_nonneg _))
  have key : (A * Real.sqrt d)*(2*(δ*Real.sqrt d)) = t*d/2 := by
    dsimp [δ]; field_simp; nlinarith [Real.sq_sqrt hdR]
  rw [key] at hp'
  nlinarith [mul_pos ht (by exact_mod_cast hd' : (0:ℝ) < d)]
