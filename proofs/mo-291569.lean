import OMAStatements.S_mo_291569

open Finset OMA.S_mo_291569
namespace AdjacentPairs

private def bit (b : Bool) : ℝ := if b then 1 else 0
private def prob (r : ℝ) (b : Bool) : ℝ := if b then r else 1-r
private def diff (r : ℝ) (b : Bool) := bit b-r

private noncomputable def avg {n : ℕ} (r : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x, mass r x * f x

private lemma weight {n : ℕ} (r : ℝ) (x : Fin n → Bool) :
    mass r x = ∏ j, prob r (x j) := rfl

private lemma normed (n : ℕ) (r : ℝ) : ∑ x : Fin n → Bool, mass r x = 1 := by
  simp only [weight]
  rw [← Fintype.prod_sum]
  simp [prob]

private lemma mono {n : ℕ} {r : ℝ} (hr : r ∈ Set.Icc 0 1)
    {f g : (Fin n → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : avg r f ≤ avg r g := by
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left (h x)
  unfold mass
  apply prod_nonneg
  intro j _
  split <;> linarith [hr.1, hr.2]

private lemma avg_const (n : ℕ) (r c : ℝ) : avg (n := n) r (fun _ => c) = c := by
  simp [avg, ← sum_mul, normed]

private lemma avg_sum {n : ℕ} {ι : Type*} (r : ℝ) (s : Finset ι)
    (f : ι → (Fin n → Bool) → ℝ) :
    avg r (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg r (f i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

private def flip {n : ℕ} (i : Fin n) (x : Fin n → Bool) (j : Fin n) :=
  if j = i then !(x j) else x j

private lemma flip_twice {n : ℕ} (i : Fin n) (x : Fin n → Bool) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip,h]

-- Flipping one bit cancels a centered score against any statistic independent of that bit.
private lemma cancel {n : ℕ} (r : ℝ) (i : Fin n) (g : (Fin n → Bool) → ℝ)
    (hg : ∀ x, g (flip i x) = g x) : avg r (fun x => diff r (x i)*g x) = 0 := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨flip i, flip i, flip_twice i, flip_twice i⟩
  let A (x : Fin n → Bool) := mass r x * (diff r (x i)*g x)
  have odd (x) : A (e x) = -A x := by
    change mass r (flip i x) * (diff r (flip i x i)*g (flip i x)) = -(mass r x * (diff r (x i)*g x))
    have split (z : Fin n → Bool) : mass r z = (∏ j ∈ univ.erase i, prob r (z j))*prob r (z i) := (prod_erase_mul _ _ (mem_univ i)).symm
    rw [hg, split (flip i x), split x]
    have rest : (∏ j ∈ univ.erase i, prob r (flip i x j)) = ∏ j ∈ univ.erase i, prob r (x j) := by
      apply prod_congr rfl
      intro j hj
      simp [flip,(mem_erase.mp hj).1]
    rw [rest]
    change _ = -((∏ j ∈ univ.erase i, prob r (x j)) * prob r (x i) * (diff r (x i)*g x))
    cases hb : x i <;> simp [flip, hb, diff, prob, bit] <;> ring
  have eqv := e.sum_comp A
  simp_rw [odd, sum_neg_distrib] at eqv
  change (∑ x, A x) = 0
  linarith

private lemma bit_avg {n : ℕ} (r : ℝ) (i : Fin n) :
    avg r (fun x => bit (x i)) = r := by
  have h := cancel r i (fun _ => 1) (fun _ => rfl)
  simpa [avg, diff, mul_sub, sum_sub_distrib, ← sum_mul, normed] using (sub_eq_zero.mp
    (show avg r (fun x => bit (x i))-r=0 by
      simpa [avg,diff,mul_sub,sum_sub_distrib,← sum_mul,normed] using h))

private lemma second {n : ℕ} (r : ℝ) (i : Fin n) (g : (Fin n → Bool) → ℝ)
    (hg : ∀ x, g (flip i x) = g x) :
    avg r (fun x => (diff r (x i))^2*g x) = r*(1-r)*avg r g := by
  have ident (b : Bool) : diff r b ^ 2 = (1-2*r)*diff r b + r*(1-r) := by
    cases b <;> simp [diff,bit] <;> ring
  calc
    _ = (1-2*r)*avg r (fun x => diff r (x i)*g x) + r*(1-r)*avg r g := by
      simp only [avg, mul_sum, ← sum_add_distrib, ident]
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [cancel _ _ _ hg]; ring

private def nbr {n : ℕ} (i : Fin n) := univ.filter (fun j : Fin n => i.val + 1 = j.val ∨ j.val + 1 = i.val)

private lemma nmem {n : ℕ} (i : Fin n) : i ∉ nbr i := by simp [nbr]
private lemma symm {n : ℕ} {i j : Fin n} : i ∈ nbr j ↔ j ∈ nbr i := by simp [nbr, or_comm]

private lemma few {n : ℕ} (i : Fin n) : (nbr i).card ≤ 2 := by
  have sub : (nbr i).image Fin.val ⊆ {i.val-1, i.val+1} := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    simp only [nbr, mem_filter, mem_univ, true_and] at hj
    simp only [mem_insert, mem_singleton]; omega
  have h := card_le_card sub
  rw [card_image_of_injective _ Fin.val_injective] at h
  exact h.trans ((card_insert_le ..).trans (by simp))

private noncomputable def active {n : ℕ} (i : Fin n) (x : Fin n → Bool) : ℝ :=
  if ∃ j ∈ nbr i, x j = true then 1 else 0

private lemma unaffected {n : ℕ} {i j : Fin n} (h : i ∉ nbr j) (x : Fin n → Bool) :
    active j (flip i x) = active j x := by
  have aux (k) (hk : k ∈ nbr j) : flip i x k = x k := by
    simp [flip, show k ≠ i by rintro rfl; contradiction]
  simp only [active]
  congr 1
  exact propext ⟨fun ⟨k,hk,hv⟩ => ⟨k,hk,aux k hk ▸ hv⟩,
    fun ⟨k,hk,hv⟩ => ⟨k,hk,(aux k hk).symm ▸ hv⟩⟩

-- Flipping a bit with no occupied neighbor preserves the number of adjacent pairs.
private lemma count_same {n : ℕ} (i : Fin n) (x : Fin n → Bool) (h : active i x = 0) :
    pairCount (flip i x) = pairCount x := by
  have off (j) (hj : j ∈ nbr i) : x j = false := by
    by_contra! hn
    simp [active, show ∃ k ∈ nbr i, x k = true from ⟨j,hj,by simpa using hn⟩] at h
  apply sum_congr rfl
  intro j _
  unfold edge
  split
  · rename_i hj
    let k : Fin n := ⟨j.val+1,hj⟩
    have hjk : k.val = j.val+1 := rfl
    change (if flip i x j && flip i x k then 1 else 0) = (if x j && x k then 1 else 0)
    by_cases hji : j = i
    · subst i
      have hk : k ∈ nbr j := by simp [nbr, hjk]
      have hne : k ≠ j := by intro he; have := congrArg Fin.val he; omega
      simp [flip,hne,off k hk]
    · by_cases hki : k = i
      · subst i
        have hj' : j ∈ nbr k := by simp [nbr,hjk]
        simp [flip,hji,off j hj']
      · simp [flip,hji,hki]
  · rfl

private lemma active_mean {n : ℕ} {r : ℝ} (hr : r ∈ Set.Icc 0 1) (i : Fin n) :
    avg r (active i) ≤ 2*r := by
  have major (x : Fin n → Bool) : active i x ≤ ∑ j ∈ nbr i, bit (x j) := by
    unfold active
    split
    · rename_i yes
      obtain ⟨j,hj,h1⟩ := yes
      have h := single_le_sum (f := fun j => bit (x j)) (fun k _ => by simp [bit]; split <;> norm_num) hj
      simpa [h1, bit] using h
    · exact sum_nonneg fun j _ => by unfold bit; split <;> norm_num
  calc
    _ ≤ avg r (fun x => ∑ j ∈ nbr i, bit (x j)) := mono hr major
    _ = ((nbr i).card:ℝ)*r := by rw [avg_sum]; simp [bit_avg]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast few i) hr.1

private noncomputable def score {n : ℕ} (r : ℝ) (i : Fin n) (x : Fin n → Bool) := diff r (x i)*active i x

private lemma score_sq {n : ℕ} {r : ℝ} (hr : r ∈ Set.Icc 0 1) (i : Fin n) :
    avg r (fun x => score r i x ^ 2) ≤ 2*r^2*(1-r) := by
  have eq (x : Fin n → Bool) : score r i x ^ 2 = diff r (x i)^2*active i x := by
    unfold score; rw [mul_pow]; unfold active; split <;> ring
  simp only [eq]
  rw [second _ _ _ (unaffected (nmem i))]
  nlinarith only [mul_le_mul_of_nonneg_left (active_mean hr i) (mul_nonneg hr.1 (sub_nonneg.mpr hr.2))]

private lemma inactive_cancel {n : ℕ} (r : ℝ) (i : Fin n) (g : ℕ → ℝ) :
    avg r (fun x => diff r (x i)*g (pairCount x)) =
    avg r (fun x => score r i x*g (pairCount x)) := by
  let h (x : Fin n → Bool) := (1-active i x)*g (pairCount x)
  have inv (x) : h (flip i x) = h x := by
    simp only [h, unaffected (nmem i)]
    by_cases ho : active i x = 0
    · rw [count_same i x ho]
    · have ha : active i x = 1 := by unfold active at *; split at ho <;> simp_all
      simp [ha]
  have eq := cancel r i h inv
  apply sub_eq_zero.mp
  rw [← eq]
  simp only [avg, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  unfold score h
  ring

private lemma orth {n : ℕ} (r : ℝ) {i j : Fin n} (hne : j ≠ i) (hn : i ∉ nbr j) :
    avg r (fun x => score r i x*score r j x) = 0 := by
  have eq (x) : score r i x*score r j x = diff r (x i)*(active i x*score r j x) := by simp [score, mul_assoc]
  simp only [eq]
  apply cancel
  intro x
  simp [score, unaffected (nmem i), unaffected hn, flip, hne]

private lemma cov_bound {n : ℕ} {r : ℝ} (hr : r ∈ Set.Icc 0 1) (i j : Fin n) :
    avg r (fun x => score r i x * score r j x) ≤ 2*r^2*(1-r) := by
  have point (x : Fin n → Bool) : score r i x * score r j x ≤ (score r i x ^ 2 + score r j x ^ 2)/2 := by
    nlinarith [sq_nonneg (score r i x-score r j x)]
  have mean := mono hr point
  have add : avg r (fun x => (score r i x ^ 2 + score r j x ^ 2)/2) =
      (avg r (fun x => score r i x^2)+avg r (fun x => score r j x^2))/2 := by
    simp only [avg, ← sum_add_distrib, ← sum_div, mul_div_assoc', mul_add]
  rw [add] at mean
  linarith [score_sq hr i, score_sq hr j]

private noncomputable def total {n : ℕ} (r : ℝ) (x : Fin n → Bool) : ℝ := ∑ i, score r i x

-- Only a score and its two neighbors can contribute to its row of the second moment.
private lemma variance {n : ℕ} {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    avg r (fun x : Fin n → Bool => total r x ^ 2) ≤ 6*n*r^2*(1-r) := by
  let B := 2*r^2*(1-r)
  have hB : 0 ≤ B := by dsimp [B]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hr.2)
  let cov (i j : Fin n) := avg r (fun x => score r i x*score r j x)
  have row (i : Fin n) : ∑ j, cov i j ≤ 3*B := by
    let s := insert i (nbr i)
    have zeros (j : Fin n) (hj : j ∉ s) : cov i j = 0 := by
      exact orth r (fun hji => hj (mem_insert.mpr (Or.inl hji)))
        (fun hi => hj (mem_insert.mpr (Or.inr (symm.mp hi))))
    calc
      _ = ∑ j ∈ s, cov i j := (sum_subset (subset_univ s) (fun j _ hj => zeros j hj)).symm
      _ ≤ ∑ _j ∈ s, B := sum_le_sum fun j _ => cov_bound hr i j
      _ = (s.card:ℝ)*B := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hB
        exact_mod_cast (show s.card ≤ 3 from (card_insert_le ..).trans (by have := few i; omega))
  have expand (x : Fin n → Bool) : total r x ^ 2 = ∑ i, ∑ j, score r i x*score r j x := by
    simp only [total, sq, sum_mul, mul_sum]
    first | rfl | exact sum_comm
  calc
    _ = ∑ i, ∑ j, cov i j := by simp only [expand, avg_sum, cov]
    _ ≤ ∑ _i : Fin n, 3*B := sum_le_sum fun i _ => row i
    _ = _ := by simp [B]; ring

private lemma score_test {n : ℕ} {r : ℝ} (hr : r ∈ Set.Icc 0 1)
    (g : ℕ → ℝ) (hg : ∀ k, |g k| ≤ 1) :
    |avg r (fun x : Fin n → Bool => total r x*g (pairCount x))|^2 ≤ 6*n*r^2*(1-r) := by
  let a := avg r (fun x : Fin n → Bool => |total r x|)
  have hpos : 0 ≤ a := by
    rw [← avg_const n r 0]
    exact mono hr fun _ => abs_nonneg _
  have bound (x : Fin n → Bool) : |total r x*g (pairCount x)| ≤ |total r x| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (hg (pairCount x)) (abs_nonneg (total r x))
  have h1 : |avg r (fun x : Fin n → Bool => total r x*g (pairCount x))| ≤ a := by
    rw [abs_le]
    constructor
    · have hh := mono hr (fun x : Fin n → Bool => neg_le_of_abs_le (bound x))
      simpa [avg, a, sum_neg_distrib] using hh
    · exact mono hr (fun x => le_of_abs_le (bound x))
  have hvar : a^2 ≤ avg r (fun x : Fin n → Bool => total r x^2) := by
    have h := mono (n:=n) hr (fun x => sq_nonneg (|total r x|-a))
    rw [avg_const] at h
    have ex : avg r (fun x : Fin n → Bool => (|total r x|-a)^2) =
        avg r (fun x : Fin n → Bool => total r x^2)-2*a*a+a^2 := by
      conv_rhs => rw [show (2*a*a) = (2*a)*avg r (fun x : Fin n → Bool => |total r x|) from rfl,
        ← avg_const n r (a^2)]
      simp only [avg, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      nlinarith only [congrArg (fun z => mass r x*z) (sq_abs (total r x))]
    linarith
  exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (hvar.trans (variance hr))

private def signbit (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def raw {n : ℕ} (r : ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i, (∏ j ∈ univ.erase i, prob r (x j))*signbit (x i)

private lemma dmass {n : ℕ} (r : ℝ) (x : Fin n → Bool) :
    HasDerivAt (fun t => mass t x) (raw r x) r := by
  apply HasDerivAt.fun_finsetProd (f := fun i t => prob t (x i))
  intro i _
  cases hb : x i
  · change HasDerivAt (fun t : ℝ => 1-t) (-1) r
    exact (hasDerivAt_id' r).const_sub 1
  · exact hasDerivAt_id' r

private lemma raw_eq {n : ℕ} (r : ℝ) (x : Fin n → Bool) :
    (r*(1-r))*raw r x = mass r x * ∑ i, diff r (x i) := by
  unfold raw
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [weight, ← prod_erase_mul (univ : Finset (Fin n)) (fun j => prob r (x j)) (mem_univ i)]
  cases hb : x i <;> simp [prob, diff, signbit, bit] <;> ring

private noncomputable def meanTest (n : ℕ) (g : ℕ → ℝ) (z : ℝ) :=
  avg (n:=n) (1-z^2) (fun x => g (pairCount x))

private noncomputable def slopeTest (n : ℕ) (g : ℕ → ℝ) (z : ℝ) :=
  (∑ x : Fin n → Bool, raw (1-z^2) x * g (pairCount x))*(-2*z)

private lemma slope_ok (n : ℕ) (g : ℕ → ℝ) (z : ℝ) :
    HasDerivAt (meanTest n g) (slopeTest n g z) z := by
  let r := 1-z^2
  have d : HasDerivAt (fun t => avg (n:=n) t (fun x => g (pairCount x)))
      (∑ x : Fin n → Bool, raw r x * g (pairCount x)) r := by
    exact HasDerivAt.fun_sum fun x _ => (dmass r x).mul_const _
  have dz : HasDerivAt (fun z : ℝ => 1-z^2) (-2*z) z := by
    simpa [neg_mul] using (hasDerivAt_pow 2 z).const_sub (1:ℝ)
  exact d.comp z dz

-- Differentiate the finite product law, then discard scores at inactive sites.
private lemma centered (n : ℕ) (g : ℕ → ℝ) (r : ℝ) :
    (r*(1-r))*(∑ x : Fin n → Bool, raw r x*g (pairCount x)) =
      avg r (fun x : Fin n → Bool => total r x*g (pairCount x)) := by
  calc
    _ = avg r (fun x : Fin n → Bool => ∑ i, diff r (x i)*g (pairCount x)) := by
      simp only [avg, mul_sum]
      apply sum_congr rfl
      intro x _
      rw [← mul_assoc, raw_eq, mul_assoc, sum_mul, mul_sum]
    _ = ∑ i : Fin n, avg r (fun x => score r i x*g (pairCount x)) := by
      rw [avg_sum]; simp_rw [inactive_cancel]
    _ = _ := by rw [← avg_sum]; simp [total, sum_mul]

private lemma derivative_bound (n : ℕ) (g : ℕ → ℝ) (hg : ∀ k, |g k| ≤ 1) {z : ℝ}
    (hz : z ∈ Set.Ioo 0 1) : |slopeTest n g z| ≤ 8*Real.sqrt n := by
  let r := 1-z^2
  have hz0 := hz.1
  have hz1 := hz.2
  have hr : 0 < r := by dsimp [r]; nlinarith [mul_pos (sub_pos.mpr hz1) (show 0 < 1+z by linarith)]
  have hs : 1-r=z^2 := by dsimp [r]; ring
  have hh : r ∈ Set.Icc 0 1 := ⟨hr.le, by dsimp [r]; nlinarith [sq_nonneg z]⟩
  let D := ∑ x : Fin n → Bool, raw r x*g (pairCount x)
  have cc : (r*(1-r))*D = avg r (fun x : Fin n → Bool => total r x*g (pairCount x)) := centered .. 
  have bound := score_test (n:=n) hh g hg
  rw [← cc, sq_abs, hs] at bound
  have cancel_pos : 0 < (r*z)^2 := by positivity
  have sm : D^2*z^2 ≤ 6*n := by
    apply (mul_le_mul_iff_left₀ cancel_pos).mp
    nlinarith only [bound]
  change |D*(-2*z)| ≤ _
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (8:ℝ), Real.sq_sqrt (by positivity)]
  nlinarith [show (0:ℝ) ≤ n by positivity]

private lemma between (n : ℕ) (g : ℕ → ℝ) (hg : ∀ k, |g k| ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    |meanTest n g b - meanTest n g a| ≤ 8*Real.sqrt n*(b-a) := by
  obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope (meanTest n g) (slopeTest n g) hab
    ((continuous_iff_continuousAt.mpr fun z => (slope_ok n g z).continuousAt).continuousOn)
    (fun z _ => slope_ok n g z)
  have bound := derivative_bound n g hg (show c ∈ Set.Ioo 0 1 from ⟨ha.trans_lt hc.1,hc.2.trans_le hb⟩)
  rwa [eq, abs_div, abs_of_pos (sub_pos.mpr hab), div_le_iff₀ (sub_pos.mpr hab)] at bound

-- The substitution p = 1 - a² removes the singularity of the derivative at p = 1.
private lemma reparam (n : ℕ) (g : ℕ → ℝ) (hg : ∀ k, |g k| ≤ 1)
    {p q : ℝ} (hp : p ∈ Set.Ico 0 1) (hq : q ∈ Set.Icc 0 1) :
    |avg (n:=n) p (fun x => g (pairCount x)) - avg (n:=n) q (fun x => g (pairCount x))| / 2
      ≤ 4 * Real.sqrt ((n:ℝ)/(1-p))*|p-q| := by
  let a := Real.sqrt (1-p)
  let b := Real.sqrt (1-q)
  have ha : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hp.2)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a^2 = 1-p := Real.sq_sqrt (sub_nonneg.mpr hp.2.le)
  have hb2 : b^2 = 1-q := Real.sq_sqrt (sub_nonneg.mpr hq.2)
  have ha1 : a ≤ 1 := by nlinarith [hp.1]
  have hb1 : b ≤ 1 := by nlinarith [hq.1]
  have lip : |meanTest n g a - meanTest n g b| ≤ 8*Real.sqrt n*|a-b| := by
    rcases lt_trichotomy a b with hab | hab | hab
    · rw [abs_sub_comm (meanTest n g a),abs_of_neg (sub_neg.mpr hab),neg_sub]
      exact between n g hg ha.le hb1 hab
    · rw [hab]; simp
    · rw [abs_of_nonneg (sub_nonneg.mpr hab.le)]
      exact between n g hg hb ha1 hab
  unfold meanTest at lip
  rw [ha2,hb2,sub_sub_cancel,sub_sub_cancel] at lip
  have ab : |p-q| = |a-b| *(a+b) := by
    rw [show p-q = -((a-b)*(a+b)) by nlinarith,abs_neg,abs_mul,abs_of_nonneg (add_nonneg ha.le hb)]
  rw [Real.sqrt_div (by positivity), ab]
  change _ ≤ 4*(Real.sqrt n/a)*_
  rw [show 4*(Real.sqrt n/a)*(|a-b| *(a+b)) = (4*Real.sqrt n*(|a-b| *(a+b)))/a by ring, le_div_iff₀ ha]
  nlinarith only [mul_le_mul_of_nonneg_right lip ha.le,
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg n) (abs_nonneg (a-b))) hb]

private lemma regroup (n : ℕ) (r : ℝ) (g : ℕ → ℝ) :
    ∑ k ∈ range (n+1), countMass n r k*g k = avg r (fun x : Fin n → Bool => g (pairCount x)) := by
  simp only [countMass, sum_mul, ite_mul, zero_mul, avg]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have hcount : pairCount x ≤ n := by
    calc
      _ ≤ ∑ _i : Fin n, 1 := by
        apply sum_le_sum
        intro i _
        unfold edge
        split_ifs <;> decide
      _ = _ := by simp
  simp [mem_range.mpr (Nat.lt_succ_of_le hcount)]

end AdjacentPairs

theorem OMA.solution : type_of% @OMA.S_mo_291569.main := by
  intro n p q hp hq
  let g (k : ℕ) : ℝ := if countMass n p k ≥ countMass n q k then 1 else -1
  have hg (k) : |g k| ≤ 1 := by dsimp [g]; split <;> norm_num
  have exact_sum :
      ∑ k ∈ range (n+1), |countMass n p k - countMass n q k| =
      AdjacentPairs.avg (n:=n) p (fun x => g (pairCount x)) - AdjacentPairs.avg (n:=n) q (fun x => g (pairCount x)) := by
    rw [← AdjacentPairs.regroup, ← AdjacentPairs.regroup, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    unfold g
    split
    · rename_i h; rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · rename_i h; rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; ring
  have h := AdjacentPairs.reparam n g hg hp hq
  rw [← exact_sum, abs_of_nonneg (sum_nonneg fun i _ => abs_nonneg _)] at h
  exact h
