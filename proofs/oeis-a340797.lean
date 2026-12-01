import OMAStatements.S_oeis_a340797

open Finset OMA.S_oeis_a340797

namespace OMA.S_oeis_a340797.Proof

-- Small exclusions used for upper bounds on all competitors.
def bad : Finset ℕ := {1, 2, 3, 4, 5, 6, 9, 11, 17, 19, 25, 49}
def exceptional : Finset ℕ := bad ∪ {169, 289, 361}
def misses (s : Finset ℕ) (n : ℕ) := (s.filter (· ∣ n)).card
def smoothMultiple : ℕ := (Nat.factorial 19) ^ 31

theorem bad_spec : ∀ d ∈ bad, ¬ Brazilian d := by
  intro d hd
  simp [bad] at hd
  rcases hd with h|h|h|h|h|h|h|h|h|h|h|h <;> subst d <;> unfold Brazilian <;> decide

theorem two_digits {n p : ℕ} (hp : 2 ≤ p) (hd : p ∣ n) (h : p+1 < n/p) : Brazilian n := by
  let b := n/p - 1
  have hb : b+1 = n/p := by dsimp [b]; omega
  have hrep : n = p + b*p := by
    have := Nat.div_mul_cancel hd
    rw [← hb, Nat.add_mul, one_mul] at this
    omega
  have hb2 : 2 ≤ b := by omega
  have hbN : b+1 < n := by nlinarith [hrep, Nat.mul_le_mul_left b hp]
  refine ⟨⟨b, by omega⟩, hb2, hbN, ?_⟩
  change (Nat.digits b n).Pairwise (· = ·)
  rw [hrep, Nat.digits_add b (by omega) _ _ (by omega) (Or.inl (by omega)),
    Nat.digits_of_lt _ _ (by omega) (by omega)]
  simp

set_option maxRecDepth 10000 in
theorem small_cases : ∀ d : Fin 401, 1 < d.val → d.val.minFac ≤ 19 →
    d.val ∈ exceptional ∨ d.val = 7 ∨ d.val = 13 ∨ d.val = 121 ∨
      d.val.minFac + 1 < d.val / d.val.minFac := by decide +kernel

theorem positive_exceptions {d : ℕ} (h : d = 7 ∨ d = 13 ∨ d = 121) : Brazilian d := by
  rcases h with rfl|rfl|rfl
  · exact ⟨2, by decide, by decide, by decide⟩
  · exact ⟨3, by decide, by decide, by decide⟩
  · exact ⟨3, by decide, by decide, by decide⟩

-- Above 400 a small prime factor supplies a two-digit representation.
theorem smooth_brazil {d : ℕ} (hd : 0 < d) (hs : d ∣ smoothMultiple) (he : d ∉ exceptional) :
    Brazilian d := by
  have hd1 : d ≠ 1 := by rintro rfl; exact he (by decide)
  let p := d.minFac
  have hprime : Nat.Prime p := Nat.minFac_prime hd1
  have hdiv : p ∣ d := Nat.minFac_dvd d
  have hp : p ≤ 19 := hprime.dvd_factorial.mp (hprime.dvd_of_dvd_pow (hdiv.trans hs))
  by_cases hsmall : d ≤ 400
  · rcases small_cases ⟨d,by omega⟩ (by simpa using (show 1 < d by omega)) hp with hx|hx|hx|hx|hx
    · exact (he hx).elim
    · exact positive_exceptions (.inl hx)
    · exact positive_exceptions (.inr (.inl hx))
    · exact positive_exceptions (.inr (.inr hx))
    · exact two_digits hprime.two_le hdiv hx
  · apply two_digits hprime.two_le hdiv
    by_contra! h
    have heq := Nat.div_mul_cancel hdiv
    have hq : d / p ≤ 20 := by omega
    have := Nat.mul_le_mul hq hp
    omega

theorem brazil_upper {n : ℕ} (hn : 0 < n) : brazilCount n + misses bad n ≤ tau n := by
  classical
  let A := n.divisors.filter Brazilian
  let B := bad.filter (· ∣ n)
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact bad_spec _ (mem_filter.mp hy).1 (mem_filter.mp hx).2
  change A.card + B.card ≤ n.divisors.card
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  intro d h
  rcases mem_union.mp h with ha|hb
  · exact (mem_filter.mp ha).1
  · exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hb).2, hn.ne'⟩

theorem brazil_lower {n : ℕ} (hs : n ∣ smoothMultiple) :
    tau n ≤ brazilCount n + misses exceptional n := by
  classical
  let A := n.divisors.filter Brazilian
  let B := exceptional.filter (· ∣ n)
  change n.divisors.card ≤ A.card + B.card
  refine (card_le_card (t := A ∪ B) ?_).trans (card_union_le ..)
  intro d hd
  obtain ⟨hdn, _⟩ := Nat.mem_divisors.mp hd
  by_cases he : d ∈ exceptional
  · exact mem_union_right _ (mem_filter.mpr ⟨he,hdn⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hd,smooth_brazil (Nat.pos_of_mem_divisors hd) (hdn.trans hs) he⟩)

-- Enumerate exponents of small primes. h is the total multiplicity still to place.
def primes : List ℕ := [2,3,5,7,11,13,17,19]

def base : List ℕ → ℕ
  | [] => 23
  | p :: ps => min p (base ps)

theorem base_bound (ps : List ℕ) (p : ℕ) (h : p ∈ ps ∨ 23 ≤ p) : base ps ≤ p := by
  induction ps with
  | nil => simpa [base] using h
  | cons q qs ih =>
    simp only [List.mem_cons] at h
    rcases h with (rfl|h)|h
    · exact min_le_left .. 
    · exact (min_le_right ..).trans (ih (.inl h))
    · exact (min_le_right ..).trans (ih (.inr h))

def tree (lo hi t b : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], u, d, h =>
    decide (hi < u * 23 ^ h ∨ (d * 2 ^ h ≤ t ∧ d * 2 ^ h < b) ∨
      (h = 0 ∧ (u < lo ∨ (d ≤ t ∧ d < b + misses bad u))))
  | p::ps, u, d, h =>
    if hi < u * base (p::ps) ^ h ∨ (d * 2 ^ h ≤ t ∧ d * 2 ^ h < b) then true
    else (List.range (h+1)).all fun j ↦ tree lo hi t b ps (u*p^j) (d*(j+1)) (h-j)

-- Every residual prime power contributes e to h and e+1 to the divisor count.
-- The size is at least u times base^h and the divisor count at most d times 2^h.
theorem tree_sound (lo hi t b n : ℕ) (hn : 0 < n) (hlo : lo ≤ n) (hhi : n ≤ hi)
    (e : ℕ → ℕ) (ps : List ℕ) (s : Finset ℕ) (u d h : ℕ)
    (avail : ∀ q ∈ s, q ∈ ps ∨ 23 ≤ q) (amount : n = u * ∏ q ∈ s, q ^ e q)
    (count : tau n = d * ∏ q ∈ s, (e q + 1)) (weight : h = ∑ q ∈ s, e q)
    (hc : tree lo hi t b ps u d h = true) : tau n ≤ t ∧ brazilCount n < b := by
  have estimates (ps : List ℕ) (s : Finset ℕ) (u d h : ℕ)
      (avail : ∀ q ∈ s, q ∈ ps ∨ 23 ≤ q) (amount : n = u * ∏ q ∈ s, q ^ e q)
      (count : tau n = d * ∏ q ∈ s, (e q + 1)) (weight : h = ∑ q ∈ s, e q) :
      ¬hi < u * base ps ^ h ∧ (d*2^h ≤ t ∧ d*2^h < b → tau n ≤ t ∧ brazilCount n < b) := by
    have size_lb : u * base ps ^ h ≤ n := by
      rw [amount,weight,← prod_pow_eq_pow_sum]
      exact Nat.mul_le_mul_left _ (Finset.prod_le_prod' (fun q hq ↦ Nat.pow_le_pow_left (base_bound _ _ (avail q hq)) _))
    have d_ub : tau n ≤ d*2^h := by
      rw [count,weight,← prod_pow_eq_pow_sum]
      exact Nat.mul_le_mul_left _ (Finset.prod_le_prod' (fun q _ ↦ (e q).lt_two_pow_self))
    have := brazil_upper hn
    omega
  induction ps generalizing s u d h with
  | nil =>
      obtain ⟨impossible,trivial_bound⟩ := estimates [] s u d h avail amount count weight
      change decide _ = true at hc
      rcases of_decide_eq_true hc with hex|ht|⟨hz,hr⟩
      · exact (impossible hex).elim
      · exact trivial_bound ht
      · subst h
        have he (q) (hq : q ∈ s) : e q = 0 := by
          have := Finset.single_le_sum (f := e) (fun _ _ ↦ Nat.zero_le _) hq
          omega
        have hprod : (∏ q ∈ s, q ^ e q) = 1 := prod_eq_one fun q hq ↦ by rw [he q hq,pow_zero]
        have hdprod : (∏ q ∈ s, (e q+1)) = 1 := prod_eq_one fun q hq ↦ by simp [he q hq]
        rw [hprod,mul_one] at amount
        rw [hdprod,mul_one] at count
        have := brazil_upper hn
        subst u
        omega
  | cons p ps ih =>
      obtain ⟨impossible,trivial_bound⟩ := estimates (p::ps) s u d h avail amount count weight
      simp only [tree] at hc
      split at hc
      · rename_i prune
        exact trivial_bound (prune.resolve_left impossible)
      · let j := if p ∈ s then e p else 0
        have hw : h = j + ∑ q ∈ s.erase p, e q := by
          rw [weight]
          by_cases hp : p ∈ s
          · simpa [j,hp] using (add_sum_erase s e hp).symm
          · simp [j,hp]
        have ha : (∏ q ∈ s, q ^ e q) = p^j * ∏ q ∈ s.erase p, q ^ e q := by
          by_cases hp : p ∈ s
          · simpa [j,hp] using (mul_prod_erase s (fun q ↦ q^e q) hp).symm
          · simp [j,hp]
        have hdv : (∏ q ∈ s, (e q+1)) = (j+1) * ∏ q ∈ s.erase p, (e q+1) := by
          by_cases hp : p ∈ s
          · simpa [j,hp] using (mul_prod_erase s (fun q ↦ e q+1) hp).symm
          · simp [j,hp]
        have hnext := List.all_eq_true.mp hc j (List.mem_range.mpr (by omega))
        refine ih (s.erase p) (u*p^j) (d*(j+1)) (h-j) ?_ ?_ ?_ (by omega) hnext
        · intro q hq
          obtain ⟨hne,hm⟩ := mem_erase.mp hq
          simpa [hne] using avail q hm
        · rw [amount,ha,mul_assoc]
        · rw [count,hdv,mul_assoc]

def intervalCheck (lo hi t b : ℕ) : Bool :=
  (List.range 32).all fun h ↦ tree lo hi t b primes 1 1 h

theorem interval_sound {lo hi t b n : ℕ} (hmax : hi < 2^32) (hn : 0 < n)
    (hlo : lo ≤ n) (hhi : n ≤ hi) (hc : intervalCheck lo hi t b = true) :
    tau n ≤ t ∧ brazilCount n < b := by
  let s := n.primeFactors
  let e := n.factorization
  let h := ∑ p ∈ s, e p
  have avail (p) (hp : p ∈ s) : p ∈ primes ∨ 23 ≤ p := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    by_cases hlt : p < 23
    · left
      have finiteCheck : ∀ i : Fin 23, i.val.Prime → i.val ∈ primes := by decide
      exact finiteCheck ⟨p,hlt⟩ hprime
    · right; omega
  have ha : n = ∏ q ∈ s, q ^ e q := Nat.prod_primeFactors_pow_factorization hn.ne'
  have ht : 2^h ≤ n := by
    rw [ha, ← prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' fun q hq ↦ Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hq).two_le _
  have h32 : h < 32 := by
    by_contra! hn
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    omega
  apply tree_sound lo hi t b n hn hlo hhi e primes s 1 1 h avail
    (by simpa using ha) (by simpa [tau,s,e] using Nat.card_divisors hn.ne') rfl
  exact List.all_eq_true.mp hc h (List.mem_range.mpr h32)

def fastTau (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (n.factorization p + 1)

def threshold (r t : ℕ) := max 14 (t - misses exceptional r)

-- At each ordinary record, retain its index and certified bounds on all earlier values.
structure Stage (r t k : ℕ) : Prop where
  positive : 0 < r
  count : t ≤ tau r
  earlier : ∀ m, 0 < m → m < r → tau m < t
  index : rank tau r = k
  cap : ∀ m, 0 < m → m < r → brazilCount m < threshold r t
  records : ∀ n, 240 ≤ n → n ≤ r → Record tau n → Record brazilCount n

theorem first_stage : Stage 1 1 1 := by
  have hr : Record tau 1 := ⟨by decide, fun m hm hlt ↦ by omega⟩
  refine ⟨by decide, by simp [tau], fun m hm hlt ↦ by omega, ?_, fun m hm hlt ↦ by omega,
    fun n hn hle ↦ by omega⟩
  classical
  simp [rank,Finset.filter_singleton,hr]

def stepCheck (r t v w : ℕ) : Bool :=
  decide (r < v ∧ t < w ∧ v < 2^32 ∧ fastTau v = w ∧ v ∣ smoothMultiple ∧
    threshold r t ≤ threshold v w ∧ (240 ≤ v → 14 ≤ w - misses exceptional v)) &&
  intervalCheck r (v-1) t (threshold v w)

theorem advance {r t k v w : ℕ} (old : Stage r t k) (hc : stepCheck r t v w = true) :
    Stage v w (k+1) := by
  classical
  obtain ⟨flags, scan⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hrv,htw,small,eval,smooth,mon,large⟩ := of_decide_eq_true flags
  have hv : 0 < v := by omega
  have hcount : tau v = w := (Nat.card_divisors hv.ne').trans eval
  have gap (m : ℕ) (hm : r ≤ m) (hlt : m < v) : tau m ≤ t ∧ brazilCount m < threshold v w :=
    interval_sound (by omega) (old.positive.trans_le hm) hm (by omega) scan
  have prev (m : ℕ) (hm : 0 < m) (hlt : m < v) : tau m < w := by
    rcases lt_or_ge m r with h|h
    · exact (old.earlier m hm h).trans htw
    · exact (gap m h hlt).1.trans_lt htw
  have cap (m : ℕ) (hm : 0 < m) (hlt : m < v) : brazilCount m < threshold v w := by
    rcases lt_or_ge m r with h|h
    · exact (old.cap m hm h).trans_le mon
    · exact (gap m h hlt).2
  have hvrec : Record tau v := ⟨hv, fun m hm hlt ↦ (prev m hm hlt).trans_le hcount.ge⟩
  have absent (m : ℕ) (hm : r < m) (hlt : m < v) : ¬ Record tau m :=
    fun H ↦ ((gap m hm.le hlt).1.trans old.count).not_gt (H.2 r old.positive hm)
  refine ⟨hv,hcount.ge,prev,?_,cap,?_⟩
  · have hs : ((Icc 1 v).filter (Record tau)) = insert v ((Icc 1 r).filter (Record tau)) := by
      ext m
      simp only [mem_filter,mem_Icc,mem_insert]
      constructor
      · rintro ⟨⟨hm,hle⟩,hrec⟩
        rcases hle.eq_or_lt with he|hlt
        · exact Or.inl he
        · exact Or.inr ⟨⟨hm,le_of_not_gt fun hx ↦ absent m hx hlt hrec⟩,hrec⟩
      · rintro (rfl|⟨⟨hm,hle⟩,hrec⟩)
        · exact ⟨⟨hv,le_rfl⟩,hvrec⟩
        · exact ⟨⟨hm,hle.trans hrv.le⟩,hrec⟩
    have hnot : v ∉ ((Icc 1 r).filter (Record tau)) := fun h ↦
      hrv.not_ge (mem_Icc.mp (mem_filter.mp h).1).2
    change ((Icc 1 v).filter (Record tau)).card = k+1
    rw [hs, card_insert_of_notMem hnot, ← old.index]
    rfl
  · intro n hn hnv hrec
    rcases hnv.eq_or_lt with rfl|hlt
    · have bound := brazil_lower smooth
      rw [hcount] at bound
      have hb : threshold n w ≤ brazilCount n := by
        rw [threshold, max_eq_right (large hn)]
        omega
      exact ⟨hv,fun m hm hmn ↦ (cap m hm hmn).trans_le hb⟩
    · exact old.records n hn (le_of_not_gt fun hx ↦ absent n hx hlt hrec) hrec

def blockCheck (r t : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (v,w)::xs => stepCheck r t v w && blockCheck v w xs

def finishRow (x : ℕ × ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => x
  | v::xs => finishRow v xs

theorem block_sound {r t k : ℕ} (rows : List (ℕ × ℕ)) (start : Stage r t k)
    (hc : blockCheck r t rows = true) :
    Stage (finishRow (r,t) rows).1 (finishRow (r,t) rows).2 (k+rows.length) := by
  induction rows generalizing r t k with
  | nil => simpa [finishRow] using start
  | cons vw xs ih =>
    rcases vw with ⟨v,w⟩
    obtain ⟨step,tail⟩ := Bool.and_eq_true_iff.mp hc
    have h := ih (advance start step) tail
    simpa [finishRow, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

-- Each row gives the next ordinary record and its divisor count. The checks
-- cover every intervening integer and certify the Brazilian record comparison.
def rows_12 : List (ℕ × ℕ) := [(2, 2), (4, 3), (6, 4), (12, 6), (24, 8), (36, 9), (48, 10), (60, 12), (120, 16), (180, 18), (240, 20)]

set_option maxHeartbeats 12000000 in
theorem stage_12 : Stage 240 20 12 :=
  block_sound rows_12 first_stage (by decide +kernel)

def rows_24 : List (ℕ × ℕ) := [(360, 24), (720, 30), (840, 32), (1260, 36), (1680, 40), (2520, 48), (5040, 60), (7560, 64), (10080, 72), (15120, 80), (20160, 84), (25200, 90)]

set_option maxHeartbeats 12000000 in
theorem stage_24 : Stage 25200 90 24 :=
  block_sound rows_24 stage_12 (by decide +kernel)

def rows_36 : List (ℕ × ℕ) := [(27720, 96), (45360, 100), (50400, 108), (55440, 120), (83160, 128), (110880, 144), (166320, 160), (221760, 168), (277200, 180), (332640, 192), (498960, 200), (554400, 216)]

set_option maxHeartbeats 12000000 in
theorem stage_36 : Stage 554400 216 36 :=
  block_sound rows_36 stage_24 (by decide +kernel)

def rows_48 : List (ℕ × ℕ) := [(665280, 224), (720720, 240), (1081080, 256), (1441440, 288), (2162160, 320), (2882880, 336), (3603600, 360), (4324320, 384), (6486480, 400), (7207200, 432), (8648640, 448), (10810800, 480)]

set_option maxHeartbeats 12000000 in
theorem stage_48 : Stage 10810800 480 48 :=
  block_sound rows_48 stage_36 (by decide +kernel)

def rows_60 : List (ℕ × ℕ) := [(14414400, 504), (17297280, 512), (21621600, 576), (32432400, 600), (36756720, 640), (43243200, 672), (61261200, 720), (73513440, 768), (110270160, 800), (122522400, 864), (147026880, 896), (183783600, 960)]

set_option maxHeartbeats 12000000 in
theorem stage_60 : Stage 183783600 960 60 :=
  block_sound rows_60 stage_48 (by decide +kernel)

def rows_69 : List (ℕ × ℕ) := [(245044800, 1008), (294053760, 1024), (367567200, 1152), (551350800, 1200), (698377680, 1280), (735134400, 1344), (1102701600, 1440), (1396755360, 1536), (2095133040, 1600)]

set_option maxHeartbeats 12000000 in
theorem stage_69 : Stage 2095133040 1600 69 :=
  block_sound rows_69 stage_60 (by decide +kernel)

end OMA.S_oeis_a340797.Proof

open OMA.S_oeis_a340797.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a340797.main := by
  have record_of_stage {r t k} (s : Stage r t k) : Record tau r :=
    ⟨s.positive, fun m hm hlt ↦ (s.earlier m hm hlt).trans_le s.count⟩
  exact ⟨record_of_stage stage_12, stage_12.index, record_of_stage stage_69, stage_69.index,
    stage_69.records⟩
