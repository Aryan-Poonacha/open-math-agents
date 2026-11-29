import OMAStatements.S_oeis_a374505

open OMA.S_oeis_a374505

namespace SquareCounterexample

def centers : Fin 30 → ℤ × ℤ :=
  ![(-30,-47),(-10,-47),(10,-47),(30,-47),
    (-30,-27),(-10,-27),(10,-27),(30,-27),
    (-30,-7),(-10,-7),(10,-7),(30,-7),
    (-30,13),(-10,13),(10,13),(30,13),
    (-50,-26),(-50,-6),(-50,14),(50,-26),(50,-6),(50,14),
    (-20,33),(0,33),(20,33),(-20,53),(0,53),(20,53),(-40,34),(40,34)]

noncomputable def points (i : Fin 30) : ℝ × ℝ :=
  ((centers i).1 / 10, (centers i).2 / 10)

set_option maxHeartbeats 3000000 in
theorem packed : Packing 7 30 points := by
  have inside : ∀ i, (|(centers i).1| + 10)^2 + (|(centers i).2| + 10)^2 ≤ 70^2 := by decide
  have apart : ∀ i j, i ≠ j →
      20 ≤ |(centers i).1 - (centers j).1| ∨ 20 ≤ |(centers i).2 - (centers j).2| := by decide
  constructor
  · intro i
    have hh : (|((centers i).1 : ℝ)| + 10)^2 + (|((centers i).2 : ℝ)| + 10)^2 ≤ 70^2 := by
      exact_mod_cast inside i
    norm_num [points, abs_div]
    nlinarith only [hh]
  · intro i j hij
    rcases apart i j hij with h | h
    · left
      have hh : (20 : ℝ) ≤ |((centers i).1 : ℝ) - (centers j).1| := by exact_mod_cast h
      norm_num [points, ← sub_div, abs_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
      exact hh
    · right
      have hh : (20 : ℝ) ≤ |((centers i).2 : ℝ) - (centers j).2| := by exact_mod_cast h
      norm_num [points, ← sub_div, abs_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
      exact hh

def cap (early : Bool) (i : Fin 15) : ℕ :=
  match i.val with
  | 4 => 4
  | 5 => if early then 5 else 6
  | 6 => 6
  | 7 => 6
  | 8 => 5
  | 9 => if early then 3 else 2
  | _ => 0

noncomputable def clearance : ℕ → ℝ
  | 0 => 7
  | 2 => 159/25
  | 3 => 6
  | 4 => 5
  | 5 => 91/25
  | _ => 1

theorem limitRow {l b : ℕ} {y : ℝ}
    (h : l ≠ 0 → (l : ℝ)^2 + y^2 ≤ (7 : ℝ)^2 ∧ (l : ℝ)^2 + (y+2)^2 ≤ (7 : ℝ)^2)
    (hd : 0 ≤ clearance b) (hs : (7 : ℝ)^2 < ((b : ℝ)+1)^2 + (clearance b)^2)
    (hfar : clearance b ≤ -y ∨ clearance b ≤ y+2) : l ≤ b := by
  by_contra! hh
  obtain ⟨hl,hu⟩ := h (by omega)
  have hbl : (b : ℝ) + 1 ≤ l := by exact_mod_cast hh
  have hw := pow_le_pow_left₀ (by positivity : 0 ≤ (b:ℝ)+1) hbl 2
  rcases hfar with hfar | hfar
  · have := pow_le_pow_left₀ hd hfar 2
    nlinarith
  · have := pow_le_pow_left₀ hd hfar 2
    nlinarith

set_option maxHeartbeats 2000000 in
theorem rowTotal {t : ℝ} (ht : t ∈ Set.Icc 0 1) (c : Fin 15 → ℕ)
    (h : RowsFit 7 t c) : ∑ i, c i ≤ 29 := by
  obtain ⟨ht0,ht1⟩ := ht
  by_cases he : t ≤ 9/25
  · have each (i : Fin 15) : c i ≤ cap true i := by
      apply limitRow (h i)
      · fin_cases i <;> norm_num [cap, clearance]
      · fin_cases i <;> norm_num [cap, clearance]
      · fin_cases i <;> norm_num [cap, clearance] <;> first | (left; linarith) | (right; linarith)
    exact (Finset.sum_le_sum (fun i _ => each i)).trans (by decide)
  · have each (i : Fin 15) : c i ≤ cap false i := by
      apply limitRow (h i)
      · fin_cases i <;> norm_num [cap, clearance]
      · fin_cases i <;> norm_num [cap, clearance]
      · fin_cases i <;> norm_num [cap, clearance] <;> first | (left; linarith) | (right; linarith)
    exact (Finset.sum_le_sum (fun i _ => each i)).trans (by decide)

end SquareCounterexample

open SquareCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a374505.main) := by
  intro hall
  obtain ⟨t,c,ht,hc,h30⟩ := hall 7 30 points packed
  have h29 := rowTotal ht c hc
  exact (by decide : ¬ (30 : ℕ) ≤ 29) (h30.trans h29)
