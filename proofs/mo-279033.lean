import OMAStatements.S_mo_279033

namespace QuarterTurn

universe u

-- The last coordinate puts the construction in any requested universe.
abbrev Point := ℤ × ℤ × ℤ × PUnit.{u+1}

-- The generators are a translation and a quarter-turn that raises the height.
def letter : Bool → Equiv.Perm Point.{u}
  | false =>
    { toFun := fun (x, y, z, p) => (x + 1, y, z, p)
      invFun := fun (x, y, z, p) => (x - 1, y, z, p)
      left_inv := by rintro ⟨x, y, z, p⟩; simp
      right_inv := by rintro ⟨x, y, z, p⟩; simp }
  | true =>
    { toFun := fun (x, y, z, p) => (-y, x, z + 1, p)
      invFun := fun (x, y, z, p) => (y, -x, z - 1, p)
      left_inv := by rintro ⟨x, y, z, p⟩; simp
      right_inv := by rintro ⟨x, y, z, p⟩; simp }

def word (l : List Bool) : Equiv.Perm Point.{u} := (l.map letter).prod

theorem word_append (l k : List Bool) :
    word.{u} (l ++ k) = word l * word k := by simp [word]

theorem word_cons (a : Bool) (l : List Bool) :
    word.{u} (a :: l) = letter a * word l := rfl

theorem height (l : List Bool) (p : Point.{u}) :
    (word l p).2.2.1 = p.2.2.1 + (l.count true : ℕ) := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    cases a <;>
      simp [word_cons, Equiv.Perm.mul_apply, letter, ih]
    omega

theorem flat {l : List Bool} (h : l.count true = 0) :
    l = List.replicate l.length false := by
  apply List.eq_replicate_length.mpr
  rintro (_ | _) hm
  · rfl
  · exact False.elim (List.count_eq_zero.mp h hm)

theorem shift (n : ℕ) (p : Point.{u}) :
    word (List.replicate n false) p = (p.1 + n, p.2.1, p.2.2.1, p.2.2.2) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    simp [List.replicate_succ, word_cons, Equiv.Perm.mul_apply, ih, letter]
    omega

def origin : Point.{u} := (0, 0, 0, PUnit.unit)

theorem word_one {l : List Bool} (h : word.{u} l = 1) : l = [] := by
  have hz := height l origin.{u}
  rw [h] at hz
  simp [origin] at hz
  have hx := congrArg (fun g : Equiv.Perm Point.{u} => (g origin).1) h
  conv at hx => lhs; rw [flat (l := l) (by omega)]
  simp [shift, origin] at hx
  simpa using hx

-- A word with one turn splits as a run of translations on each side.
-- The image of the origin records both run lengths in its first two coordinates.
theorem word_letter {l : List Bool} {a : Bool} (h : word.{u} l = letter a) :
    l = [a] := by
  have hz := height l origin.{u}
  rw [h] at hz
  cases a with
  | false =>
    simp [origin, letter] at hz
    have hx := congrArg (fun g : Equiv.Perm Point.{u} => (g origin).1) h
    conv at hx => lhs; rw [flat (l := l) (by omega)]
    simp [shift, origin, letter] at hx
    rw [flat (l := l) (by omega), show l.length = 1 by omega]
    rfl
  | true =>
    simp [origin, letter] at hz
    have hm : true ∈ l := by
      by_contra hn
      have := List.count_eq_zero.mpr hn
      omega
    obtain ⟨r, s, rfl⟩ := List.mem_iff_append.mp hm
    simp at hz
    have hr := flat (l := r) (by omega)
    have hs := flat (l := s) (by omega)
    have he := DFunLike.congr_fun h origin
    rw [word_append, word_cons, hr, hs] at he
    simp [Equiv.Perm.mul_apply, shift, origin, letter] at he
    obtain ⟨hr0, hs0⟩ := he
    simp [hr0, hs0]

def mon : Submonoid (Equiv.Perm Point.{u}) where
  carrier := {g | ∃ l, word l = g}
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    rintro x y ⟨l, rfl⟩ ⟨k, rfl⟩
    exact ⟨l ++ k, word_append l k⟩

def eval (l : List Bool) : mon.{u} := ⟨word l, l, rfl⟩

theorem eval_append (l k : List Bool) : eval.{u} (l ++ k) = eval l * eval k :=
  Subtype.ext (word_append l k)

theorem eval_surj (x : mon.{u}) : ∃ l, eval l = x := by
  obtain ⟨l,h⟩ := x.property
  exact ⟨l, Subtype.ext h⟩

theorem unit_word {l : List Bool} (h : IsUnit (eval.{u} l)) : l = [] := by
  obtain ⟨y, hy⟩ := h.exists_right_inv
  obtain ⟨k, rfl⟩ := eval_surj y
  rw [← eval_append] at hy
  have := word_one (congrArg Subtype.val hy)
  simpa using (List.append_eq_nil_iff.mp this).1

def atom (a : Bool) : mon.{u} := eval [a]

theorem atom_irred (a : Bool) : Irreducible (atom.{u} a) := by
  constructor
  · intro hu
    have := unit_word hu
    simp at this
  · intro x y h
    obtain ⟨l, rfl⟩ := eval_surj x
    obtain ⟨k, rfl⟩ := eval_surj y
    rw [← eval_append] at h
    have hw : word.{u} (l ++ k) = word [a] := congrArg Subtype.val h.symm
    have hs := word_letter (by simpa [word] using hw : word.{u} (l ++ k) = letter a)
    rcases List.append_eq_singleton_iff.mp hs with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact Or.inl isUnit_one
    · exact Or.inr isUnit_one

theorem all_atoms {x : mon.{u}} (hx : Irreducible x) : ∃ a, x = atom a := by
  obtain ⟨l,rfl⟩ := eval_surj x
  cases l with
  | nil => exact (hx.ne_one rfl).elim
  | cons a l =>
    cases l with
    | nil => exact ⟨a,rfl⟩
    | cons b k =>
      have he := eval_append.{u} [a] (b :: k)
      rcases hx.isUnit_or_isUnit he with h | h
      · have := unit_word h
        simp at this
      · have := unit_word h
        simp at this

theorem prod_atoms (l : List Bool) : (l.map atom.{u}).prod = eval l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    exact (eval_append [a] l).symm

open OMA.S_mo_279033

theorem word_length {l : List Bool} (hl : l ≠ []) : l.length ∈ lengths (eval.{u} l) := by
  refine Or.inr ⟨?_, List.length_pos_of_ne_nil hl, l.map atom,
    prod_atoms l, List.length_map _, ?_⟩
  · intro h
    exact hl (word_one (congrArg Subtype.val h))
  · intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact atom_irred b

theorem atomic (x : mon.{u}) (hx : ¬ IsUnit x) : (lengths x).Nonempty := by
  obtain ⟨l,rfl⟩ := eval_surj x
  exact ⟨_, word_length (by rintro rfl; exact hx isUnit_one)⟩

theorem finite_atoms : finiteAtomsUpToAssociates mon.{u} := by
  refine ⟨Set.range atom, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨a,rfl⟩
    exact atom_irred a
  · intro b hb
    obtain ⟨a,rfl⟩ := all_atoms hb
    exact ⟨atom a, ⟨a,rfl⟩, 1, 1, by simp⟩

-- Two turns negate both horizontal coordinates, so translations on either side cancel.
theorem sandwich (n : ℕ) :
    eval.{u} (List.replicate n false ++ [true,true] ++ List.replicate n false) =
      eval [true,true] := by
  apply Subtype.ext
  change word _ = word _
  apply Equiv.ext
  rintro ⟨x,y,z,p⟩
  simp only [word_append, Equiv.Perm.mul_apply, word_cons, shift]
  simp [letter, word]

end QuarterTurn

open QuarterTurn in
theorem OMA.solution : type_of% @OMA.S_mo_279033.main := by
  intro h
  have hc (x y : mon) (hxy : x * y = x ∨ y * x = x) : IsUnit y := by
    have : y = 1 := by
      rcases hxy with h1 | h2
      · exact mul_left_cancel (h1.trans (mul_one x).symm)
      · exact mul_right_cancel (h2.trans (one_mul x).symm)
    simp [this]
  have hn : ¬ IsUnit (eval [true,true]) := by
    intro hu
    have := unit_word hu
    simp at this
  obtain ⟨B,hB⟩ := (h mon atomic hc finite_atoms _ hn).1.bddAbove
  have hm := word_length (l := List.replicate B false ++ [true,true] ++
      List.replicate B false) (by simp)
  rw [sandwich] at hm
  have := hB hm
  simp at this
