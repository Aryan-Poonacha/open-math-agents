import OMAStatements.S_mo_431630

open Set

namespace OMA.P_mo_431630

/-- Sequences of natural numbers that are eventually 1. -/
def S : Type := {s : ℕ → ℕ // ∃ N, ∀ n, N ≤ n → s n = 1}

/-- A set of sequences is bounded when each coordinate is bounded on it. -/
def Bdd (A : Set S) : Prop := ∀ k, ∃ M, ∀ s ∈ A, s.1 k ≤ M

/-- The space: all two-valued functions on `S`. -/
def X : Type := S → Bool

/-- A set is open when around each of its points it contains a cylinder over a bounded set. -/
def Op (U : Set X) : Prop := ∀ x ∈ U, ∃ A, Bdd A ∧ ∀ y : X, (∀ s ∈ A, y s = x s) → y ∈ U

instance tX : TopologicalSpace X where
  IsOpen := Op
  isOpen_univ := fun x _ => ⟨∅, fun k => ⟨0, by simp⟩, fun y _ => mem_univ y⟩
  isOpen_inter := by
    intro U V hU hV x hx
    obtain ⟨A, hA, hAU⟩ := hU x hx.1
    obtain ⟨B, hB, hBV⟩ := hV x hx.2
    refine ⟨A ∪ B, fun k => ?_, fun y hy =>
      ⟨hAU y fun s hs => hy s (Or.inl hs), hBV y fun s hs => hy s (Or.inr hs)⟩⟩
    obtain ⟨M, hM⟩ := hA k
    obtain ⟨N, hN⟩ := hB k
    exact ⟨max M N, fun s hs => hs.elim (fun h => (hM s h).trans (le_max_left _ _))
      (fun h => (hN s h).trans (le_max_right _ _))⟩
  isOpen_sUnion := by
    intro 𝒰 h x hx
    obtain ⟨U, hU, hxU⟩ := hx
    obtain ⟨A, hA, hAU⟩ := h U hU x hxU
    exact ⟨A, hA, fun y hy => ⟨U, hU, hAU y hy⟩⟩

theorem opn (s : S) (b : Bool) : IsOpen {x : X | x s = b} := by
  intro x hx
  refine ⟨{s}, fun k => ⟨s.1 k, ?_⟩, fun y hy => (hy s rfl).trans hx⟩
  rintro r rfl
  exact le_rfl

/-- Prepend `i` to a sequence. -/
def pfun (i : ℕ) (s : S) : S :=
  ⟨fun n => if n = 0 then i else s.1 (n - 1), by
    obtain ⟨N, hN⟩ := s.2
    refine ⟨N + 1, fun n hn => ?_⟩
    dsimp only
    rw [if_neg (by omega)]
    exact hN _ (by omega)⟩

theorem pfun_zero (i : ℕ) (s : S) : (pfun i s).1 0 = i := rfl

theorem pfun_succ (i k : ℕ) (s : S) : (pfun i s).1 (k + 1) = s.1 k := rfl

/-- Splitting off the head is a bijection. -/
def pe : ℕ × S ≃ S where
  toFun q := pfun q.1 q.2
  invFun t := (t.1 0, ⟨fun n => t.1 (n + 1), by
    obtain ⟨N, hN⟩ := t.2
    exact ⟨N, fun n hn => hN _ (by omega)⟩⟩)
  left_inv q := by
    obtain ⟨i, s⟩ := q
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp [pfun]
    · funext n
      simp [pfun]
  right_inv t := by
    refine Subtype.ext (funext fun n => ?_)
    rcases n with _ | n
    · simp [pfun]
    · simp [pfun]

/-- Prepend `i` zeros to the sequence with its first entry raised by one. -/
def bfun (i : ℕ) (s : S) : S :=
  ⟨fun n => if n < i then 0 else if n = i then s.1 0 + 1 else s.1 (n - i), by
    obtain ⟨N, hN⟩ := s.2
    refine ⟨N + i + 1, fun n hn => ?_⟩
    dsimp only
    rw [if_neg (by omega), if_neg (by omega)]
    exact hN _ (by omega)⟩

theorem bfun_lt {i n : ℕ} (s : S) (h : n < i) : (bfun i s).1 n = 0 := by
  simp [bfun, h]

theorem bfun_eq (i : ℕ) (s : S) : (bfun i s).1 i = s.1 0 + 1 := by
  simp [bfun]

theorem bfun_gt (i k : ℕ) (s : S) : (bfun i s).1 (i + (k + 1)) = s.1 (k + 1) := by
  simp [bfun]

theorem bfun_ge (i k : ℕ) (s : S) : s.1 k ≤ (bfun i s).1 (i + k) := by
  rcases k with _ | k
  · rw [add_zero, bfun_eq]
    exact Nat.le_succ _
  · rw [bfun_gt]

theorem bfun_le (i k : ℕ) (s : S) : (bfun i s).1 (i + k) ≤ s.1 k + 1 := by
  rcases k with _ | k
  · rw [add_zero, bfun_eq]
  · rw [bfun_gt]
    exact Nat.le_succ _

theorem b_bij : Function.Bijective (fun q : ℕ × S => bfun q.1 q.2) := by
  constructor
  · rintro ⟨i, s⟩ ⟨j, r⟩ h
    have hv : ∀ n, (bfun i s).1 n = (bfun j r).1 n := fun n => congrArg (fun t : S => t.1 n) h
    have hij : i = j := by
      rcases lt_trichotomy i j with h1 | h1 | h1
      · have h2 := hv i
        rw [bfun_eq, bfun_lt r h1] at h2
        omega
      · exact h1
      · have h2 := hv j
        rw [bfun_eq, bfun_lt s h1] at h2
        omega
    subst hij
    refine Prod.ext rfl (Subtype.ext (funext fun n => ?_))
    rcases n with _ | n
    · have h2 := hv i
      rw [bfun_eq, bfun_eq] at h2
      show s.1 0 = r.1 0
      omega
    · have h2 := hv (i + (n + 1))
      rw [bfun_gt, bfun_gt] at h2
      exact h2
  · intro t
    obtain ⟨N, hN⟩ := t.2
    have hex : ∃ n, t.1 n ≠ 0 := ⟨N, by rw [hN N le_rfl]; norm_num⟩
    refine ⟨(Nat.find hex, ⟨fun n => if n = 0 then t.1 (Nat.find hex) - 1 else t.1 (Nat.find hex + n),
      N + 1, fun n hn => ?_⟩), Subtype.ext (funext fun n => ?_)⟩
    · dsimp only
      rw [if_neg (by omega)]
      exact hN _ (by omega)
    · show (bfun _ _).1 n = t.1 n
      rcases lt_trichotomy n (Nat.find hex) with h1 | h1 | h1
      · rw [bfun_lt _ h1]
        exact (not_not.mp (Nat.find_min hex h1)).symm
      · subst h1
        rw [bfun_eq]
        have h3 := Nat.find_spec hex
        simp only [if_true]
        omega
      · obtain ⟨k, rfl⟩ : ∃ k, n = Nat.find hex + (k + 1) := ⟨n - Nat.find hex - 1, by omega⟩
        rw [bfun_gt]
        simp

/-- The second relabelling as a bijection. -/
noncomputable def be : ℕ × S ≃ S := Equiv.ofBijective _ b_bij

theorem be_apply (i : ℕ) (s : S) : be (i, s) = bfun i s := rfl

theorem pe_apply (i : ℕ) (s : S) : pe (i, s) = pfun i s := rfl

/-- Relabelling the bits along a bijection `e`. -/
def E (e : ℕ × S ≃ S) : (ℕ → X) ≃ X where
  toFun f := fun t => f (e.symm t).1 (e.symm t).2
  invFun x := fun i s => x (e (i, s))
  left_inv f := by
    funext i s
    simp
  right_inv x := by
    funext t
    simp

/-- The box topology on the sequences of points of `X`. -/
def box : TopologicalSpace (ℕ → X) :=
  TopologicalSpace.generateFrom
    {s : Set (ℕ → X) | ∃ U : ℕ → Set X, (∀ i, IsOpen (U i)) ∧ s = Set.pi Set.univ U}

theorem cyl_open (e : ℕ × S ≃ S) (A : Set S) (i : ℕ) (f : ℕ → X)
    (hb : Bdd {s | e (i, s) ∈ A}) : IsOpen {x : X | ∀ s, e (i, s) ∈ A → x s = f i s} := by
  intro x hx
  exact ⟨{s | e (i, s) ∈ A}, hb, fun y hy s hs => (hy s hs).trans (hx s hs)⟩

theorem cont1 : Continuous (E pe) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_pi_iff]
  intro f hf
  obtain ⟨A, hA, hAU⟩ := hU _ hf
  obtain ⟨M0, hM0⟩ := hA 0
  refine ⟨Finset.range (M0 + 1), fun i => {x : X | ∀ s, pe (i, s) ∈ A → x s = f i s}, ?_, ?_⟩
  · intro i _
    refine ⟨cyl_open pe A i f fun k => ?_, fun s _ => rfl⟩
    obtain ⟨M, hM⟩ := hA (k + 1)
    exact ⟨M, fun s hs => by
      have h2 := hM _ hs
      rwa [pe_apply, pfun_succ] at h2⟩
  · intro h hh
    refine hAU _ fun t ht => ?_
    have hi : (pe.symm t).1 ∈ (↑(Finset.range (M0 + 1)) : Set ℕ) :=
      Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (hM0 t ht)))
    refine hh (pe.symm t).1 hi (pe.symm t).2 ?_
    show pe (pe.symm t) ∈ A
    rw [pe.apply_symm_apply]
    exact ht

theorem cont2 : Continuous (E pe).symm := by
  refine continuous_pi fun i => ?_
  rw [continuous_def]
  intro U hU x hx
  obtain ⟨A, hA, hAU⟩ := hU _ hx
  refine ⟨(fun s => pe (i, s)) '' A, fun k => ?_, fun y hy => hAU _ fun s hs => hy _ ⟨s, hs, rfl⟩⟩
  rcases k with _ | k
  · refine ⟨i, ?_⟩
    rintro _ ⟨s, _, rfl⟩
    exact le_of_eq (pfun_zero i s)
  · obtain ⟨M, hM⟩ := hA k
    refine ⟨M, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hM s hs

theorem cont3 : @Continuous (ℕ → X) X box tX (E be) := by
  let _ := box
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro f hf
  obtain ⟨A, hA, hAU⟩ := hU _ hf
  refine ⟨Set.pi Set.univ fun i => {x : X | ∀ s, be (i, s) ∈ A → x s = f i s}, ?_, ?_,
    fun i _ s _ => rfl⟩
  · intro h hh
    refine hAU _ fun t ht => ?_
    refine hh (be.symm t).1 (mem_univ _) (be.symm t).2 ?_
    show be (be.symm t) ∈ A
    rw [be.apply_symm_apply]
    exact ht
  · refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, fun i => ?_, rfl⟩
    refine cyl_open be A i f fun k => ?_
    obtain ⟨M, hM⟩ := hA (i + k)
    exact ⟨M, fun s hs => (bfun_ge i k s).trans (hM _ hs)⟩

theorem cont4 : @Continuous X (ℕ → X) tX box (E be).symm := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨U, hU, rfl⟩
  intro x hx
  have hx' : ∀ i, (fun s => x (be (i, s))) ∈ U i := fun i => hx i (mem_univ i)
  choose A hA hAU using fun i => hU i _ (hx' i)
  choose M hM using hA
  refine ⟨{t | ∃ i s, s ∈ A i ∧ t = be (i, s)}, fun k => ?_,
    fun y hy i _ => hAU i _ fun s hs => hy _ ⟨i, s, hs, rfl⟩⟩
  refine ⟨∑ i ∈ Finset.range (k + 1), (M i (k - i) + 1), ?_⟩
  rintro _ ⟨i, s, hs, rfl⟩
  rw [be_apply]
  by_cases hik : k < i
  · rw [bfun_lt s hik]
    exact Nat.zero_le _
  · obtain ⟨j, rfl⟩ : ∃ j, k = i + j := ⟨k - i, by omega⟩
    have h1 := bfun_le i j s
    have h2 := hM i j s hs
    have h3 := Finset.single_le_sum (f := fun i' => M i' (i + j - i') + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show i < i + j + 1 by omega))
    simp only [Nat.add_sub_cancel_left] at h3
    omega

end OMA.P_mo_431630

open OMA.P_mo_431630 in
theorem OMA.solution : type_of% @OMA.S_mo_431630.main := by
  refine ⟨X, ℕ, tX, inferInstance, ?_, ⟨?_⟩⟩
  · intro h
    obtain ⟨s0⟩ : Nonempty S := ⟨⟨fun _ => 1, 0, fun _ _ => rfl⟩⟩
    have hU : @IsOpen X tX {x : X | x s0 = true} := opn s0 true
    rw [h, TopologicalSpace.isOpen_top_iff] at hU
    rcases hU with hU | hU
    · have h1 : (fun _ => true : X) ∈ ({x : X | x s0 = true} : Set X) := rfl
      rw [hU] at h1
      exact h1
    · have h1 : (fun _ => false : X) ∈ ({x : X | x s0 = true} : Set X) := by
        rw [hU]
        exact mem_univ _
      exact Bool.false_ne_true h1
  · exact @Homeomorph.mk (ℕ → X) (ℕ → X) _ box ((E pe).trans (E be).symm)
      ((@continuous_def (ℕ → X) (ℕ → X) _ box _).mpr fun U hU =>
        (continuous_def.mp cont1) _ ((@continuous_def X (ℕ → X) tX box _).mp cont4 U hU))
      ((@continuous_def (ℕ → X) (ℕ → X) box _ _).mpr fun U hU =>
        (@continuous_def (ℕ → X) X box tX _).mp cont3 _ ((continuous_def.mp cont2) U hU))
