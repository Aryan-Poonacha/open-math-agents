import OMAStatements.S_mo_322220

open Filter Complex Real Finset
open OMA.S_mo_322220

namespace RotationExample

abbrev Word := List (Fin 2)
def step (θ : ℝ) (i : Fin 2) := if i = 0 then θ else 1
def chance (p : ℝ) (i : Fin 2) := if i = 0 then p else 1-p

lemma alpha_cons (θ : ℝ) (i : Fin 2) (w : Word) : alpha θ (i::w) = step θ i + alpha θ w := rfl
lemma prob_cons (p : ℝ) (i : Fin 2) (w : Word) : prob p (i::w) = chance p i * prob p w := rfl

def stop (θ R : ℝ) (w : Word) : Prop :=
  if R ≤ 0 then w = [] else w ∈ T θ R

lemma stop_nil (θ R : ℝ) : stop θ R [] ↔ R ≤ 0 := by
  by_cases h : R ≤ 0 <;> simp [stop,T,h]

lemma stop_cons {θ R : ℝ} (hθ : 0 < θ) (i : Fin 2) (w : Word) :
    stop θ R (i::w) ↔ 0 < R ∧ stop θ (R-step θ i) w := by
  have hs : 0 < step θ i := by unfold step; split <;> positivity
  have hnon (v : Word) : 0 ≤ alpha θ v := by
    induction v with
    | nil => simp [alpha]
    | cons j v ih =>
      rw [alpha_cons]
      have : 0 ≤ step θ j := by unfold step; split <;> positivity
      positivity
  by_cases h : R ≤ 0
  · simp [stop,h,not_lt.mpr h]
  have hr := lt_of_not_ge h
  cases w with
  | nil =>
    rw [stop_nil]
    simp only [stop,if_neg h,T,Set.mem_setOf_eq,ne_eq,List.cons_ne_nil,not_false_eq_true,
      true_and,alpha_cons]
    change (R ≤ step θ i + 0 ∧ 0 < R) ↔ 0 < R ∧ R - step θ i ≤ 0
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  | cons j w =>
    have he : (i::j::w).dropLast = i::(j::w).dropLast := rfl
    simp only [stop,if_neg h,hr,true_and,T,Set.mem_setOf_eq,ne_eq,List.cons_ne_nil,not_false_eq_true,
      he,alpha_cons]
    split <;> rename_i hb
    · have := hnon (j::w).dropLast
      simp only [List.cons_ne_nil,iff_false,not_and]
      intro _
      linarith
    · constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

noncomputable def front (θ : ℝ) : ℕ → ℝ → Finset Word
  | 0, R => if R ≤ 0 then {[]} else ∅
  | n+1, R => if R ≤ 0 then {[]} else
    ((front θ n (R-θ)).image (List.cons 0)) ∪ ((front θ n (R-1)).image (List.cons 1))

lemma front_spec {θ : ℝ} (ht : 0 < θ) (n : ℕ) (R : ℝ) (w : Word) :
    w ∈ front θ n R ↔ stop θ R w ∧ w.length ≤ n := by
  induction n generalizing R w with
  | zero =>
    cases w with
    | nil => by_cases hr : R ≤ 0 <;> simp [front,stop_nil,hr]
    | cons i w => by_cases hr : R ≤ 0 <;> simp [front,hr]
  | succ n ih =>
    by_cases hr : R ≤ 0
    · cases w <;> simp [front,stop,hr]
    have hp := lt_of_not_ge hr
    cases w with
    | nil => simp [front,hr,stop_nil]
    | cons i w =>
      fin_cases i <;> simp [front,hr,stop_cons ht,step,hp,ih]

lemma theta_length {θ : ℝ} (ht : θ ≤ 1) (w : Word) :
    θ * w.length ≤ alpha θ w := by
  induction w with
  | nil => simp [alpha]
  | cons i w ih =>
    simp only [alpha_cons, List.length_cons, Nat.cast_add_one]
    have : θ ≤ step θ i := by unfold step; split <;> simp_all
    linarith

lemma front_eq {θ R : ℝ} (hθ : 0 < θ) (h1 : θ ≤ 1) (hr : 0 < R)
    (n : ℕ) (hn : R ≤ θ*n) : (front θ n R : Set Word) = T θ R := by
  ext w
  rw [Finset.mem_coe,front_spec hθ,stop,if_neg (not_le.mpr hr),and_iff_left_iff_imp]
  intro hw
  have hl := theta_length h1 w.dropLast
  obtain ⟨hne,_,hdrop⟩ := hw
  have hlen : 1 ≤ w.length := List.length_pos_iff.mpr hne
  rw [List.length_dropLast, Nat.cast_sub hlen,Nat.cast_one] at hl
  by_contra! hh
  have hlarge : (n : ℝ) ≤ w.length-1 := by
    have hc : (n:ℝ)+1 ≤ w.length := by exact_mod_cast hh
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hlarge hθ.le]

noncomputable def wave (r : ℝ) : ℂ := Complex.exp ((2 * Real.pi * r : ℝ) * Complex.I)

lemma wave_add (a b : ℝ) : wave (a+b) = wave a * wave b := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_wave (a : ℝ) : ‖wave a‖ = 1 := by rw [wave,Complex.norm_exp]; simp

noncomputable def val (θ p R : ℝ) (w : Word) := (prob p w : ℂ) * wave (alpha θ w - R)

noncomputable def S (θ p : ℝ) (n : ℕ) (R : ℝ) := ∑ w ∈ front θ n R, val θ p R w

lemma val_cons (θ p R : ℝ) (i : Fin 2) (w : Word) :
    val θ p R (i::w) = (chance p i : ℂ) * val θ p (R - step θ i) w := by
  unfold val
  rw [alpha_cons,prob_cons,Complex.ofReal_mul]
  ring_nf

lemma S_base (θ p : ℝ) (n : ℕ) {R : ℝ} (hr : R ≤ 0) : S θ p n R = wave (-R) := by
  cases n <;> simp [S,front,hr,val,alpha,prob]

lemma S_step (θ p : ℝ) (n : ℕ) {R : ℝ} (hr : 0 < R) :
    S θ p (n+1) R = (p : ℂ)*S θ p n (R-θ) + ((1-p : ℝ) : ℂ)*S θ p n (R-1) := by
  unfold S
  rw [front,if_neg (not_le.mpr hr),Finset.sum_union]
  · rw [Finset.sum_image,Finset.sum_image]
    · simp [val_cons,step,chance,Finset.mul_sum]
    all_goals intro a ha b hb he; simpa using he
  · rw [Finset.disjoint_left]
    intro w hw0 hw1
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hw0
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hw1
    simp at hb

lemma S_eq {θ R : ℝ} (ht : 0 < θ) (h1 : θ ≤ 1) (hr : 0 < R)
    (n : ℕ) (hn : R ≤ θ*n) (p : ℝ) :
    H θ p R * wave (-R) = S θ p n R := by
  unfold H S
  rw [← front_eq ht h1 hr n hn]
  let f := fun w : Word ↦ (prob p w : ℂ) * Complex.exp (2*(Real.pi:ℂ)*Complex.I*(alpha θ w:ℂ))
  change (∑' w : ↥(front θ n R), f w) * wave (-R) = _
  rw [Finset.tsum_subtype (front θ n R) f, Finset.sum_mul]
  dsimp [f]
  apply Finset.sum_congr rfl
  intro w hw
  unfold val
  rw [sub_eq_add_neg,wave_add,← mul_assoc]
  congr 2
  unfold wave
  congr 1
  push_cast
  ring

end RotationExample

namespace RotationExample

noncomputable def p : ℝ := 999/1000

lemma S_norm (θ : ℝ) (n : ℕ) (R : ℝ) : ‖S θ p n R‖ ≤ 1 := by
  induction n generalizing R with
  | zero =>
    by_cases h : R ≤ 0
    · rw [S_base _ _ _ h,norm_wave]
    · simp [S,front,h]
  | succ n ih =>
    rcases le_or_gt R 0 with h|h
    · rw [S_base _ _ _ h,norm_wave]
    rw [S_step _ _ _ h]
    apply (norm_add_le _ _).trans
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    norm_num [p] at ih ⊢
    linarith [ih (R-θ),ih (R-1)]

lemma S_bound (θ : ℝ) (ht : 1/20 ≤ θ) (hθ : θ ≤ 1/6)
    (n : ℕ) {R : ℝ} (hr : 0 < R) (hn : R ≤ θ*n) :
    1/4 - min R 1 / 8 ≤ (S θ p n R).re := by
  induction n generalizing R with
  | zero => simp at hn; linarith
  | succ n ih =>
    push_cast at hn
    rw [S_step _ _ _ hr,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    have hl : -1 ≤ (S θ p n (R-1)).re := by
      linarith [neg_le_abs (S θ p n (R-1)).re, Complex.abs_re_le_norm (S θ p n (R-1)), S_norm θ n (R-1)]
    by_cases hR : R ≤ θ
    · rw [S_base _ _ _ (sub_nonpos.mpr hR)]
      have hc : (1:ℝ)/2 ≤ (wave (-(R-θ))).re := by
        rw [wave,Complex.exp_ofReal_mul_I_re,← Real.cos_pi_div_three]
        apply Real.cos_le_cos_of_nonneg_of_le_pi
        · nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hR)]
        · linarith [Real.pi_pos]
        · nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ 1/6 - (θ-R) by linarith)]
      have hmin : 0 ≤ min R 1 := le_min hr.le zero_le_one
      unfold p at *
      linarith
    have hs := ih (R := R-θ) (by linarith) (by linarith)
    by_cases hR1 : R ≤ 1
    · rw [min_eq_left hR1]
      rw [min_eq_left (by linarith : R-θ ≤ 1)] at hs
      unfold p at *
      linarith
    · have hl' := ih (R := R-1) (by linarith) (by nlinarith)
      rw [min_eq_right (by linarith)]
      have a := min_le_right (R-θ) 1
      have b := min_le_right (R-1) 1
      unfold p at *
      linarith

end RotationExample

open RotationExample

theorem OMA.solution : type_of% @OMA.S_mo_322220.main := by
  intro hall
  let θ := Real.sqrt 2 / 20
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs := Real.sqrt_nonneg 2
  have ht : (1:ℝ)/20 ≤ θ := by dsimp [θ]; nlinarith
  have hu : θ ≤ 1/6 := by dsimp [θ]; nlinarith
  have hp : 0 < θ := by linarith
  have hθ : Irrational θ := by
    simpa [θ] using irrational_sqrt_two.div_natCast (m := 20) (by decide)
  have hz := hall θ p ⟨hp.le,by linarith⟩ hθ (by norm_num [p]) (by norm_num [p])
  have he := Metric.tendsto_nhds.mp hz (1/8) (by norm_num)
  obtain ⟨R,hr,hsmall⟩ := ((eventually_gt_atTop (0:ℝ)).and he).exists
  obtain ⟨n,hn⟩ := exists_nat_gt (R/θ)
  have hN : R ≤ θ*n := by rw [div_lt_iff₀ hp] at hn; linarith
  have hb := S_bound θ ht hu n hr hN
  have heq := congrArg norm (S_eq hp (by linarith) hr n hN p)
  rw [norm_mul,norm_wave,mul_one] at heq
  rw [dist_zero_right] at hsmall
  linarith [Complex.re_le_norm (S θ p n R),min_le_right R 1]
