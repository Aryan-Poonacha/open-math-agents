import OMAStatements.S_mo_333362

open SimpleGraph OMA.S_mo_333362
namespace CriticalFamily

abbrev V (m : ℕ) := Fin (2*m+7)

def edge (m x y : ℕ) : Prop := x < y ∧
    ((x = 0 ∧ y = 1) ∨ (2 ≤ x ∧ y < 6) ∨ (x < 2 ∧ 6 ≤ y) ∨
     (x = 2 ∧ y = 2*m+6) ∨ (3 ≤ x ∧ x < 6 ∧ y = 6) ∨ (6 ≤ x ∧ y = x+1))

def graph (m : ℕ) : SimpleGraph (V m) where
  Adj x y := edge m x y ∨ edge m y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by rcases h with h|h <;> exact lt_irrefl _ h.1⟩

def five (x : ℕ) := if x < 2 then 2+x else if x=2 then 4 else if x<6 then x-2 else x%2

theorem colfive (m : ℕ) : (graph m).Colorable 5 := by
  have small (x : ℕ) : five x < 5 := by unfold five; split_ifs <;> omega
  have proper (x y : ℕ) (he : edge m x y) : five x ≠ five y := by
    unfold edge at he
    unfold five
    split_ifs <;> omega
  exact ⟨Coloring.mk (fun x => ⟨five x, small x⟩)
    (by rintro x y (h|h) e <;> first | exact proper _ _ h (congrArg Fin.val e) | exact proper _ _ h (congrArg Fin.val e.symm))⟩

theorem four_forced : ∀ a b c x y : Fin 4, a ≠ b → b ≠ c → a ≠ c →
    a ≠ x → b ≠ x → x ≠ c → a ≠ y → b ≠ y → c ≠ y → x = y := by
  intro a b c x y; omega

theorem four_exhaust : ∀ a b c d u : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c →
    b ≠ d → c ≠ d → a ≠ u → b ≠ u → c ≠ u → d ≠ u → False := by
  intro a b c d u; omega

theorem notfour (m : ℕ) : ¬ (graph m).Colorable 4 := by
  rintro ⟨c⟩
  let f (x : ℕ) : Fin 4 := if h : x < 2*m+7 then c ⟨x,h⟩ else 0
  have valid (x y : ℕ) (hl : y < 2*m+7) (he : edge m x y) : f x ≠ f y := by
    have hx : x < 2*m+7 := he.1.trans hl
    simpa only [f, dif_pos hx, dif_pos hl] using
      (c.valid (show (graph m).Adj ⟨x,hx⟩ ⟨y,hl⟩ from Or.inl he))
  have h01 : f 0 ≠ f 1 := valid _ _ (by omega) (by unfold edge; omega)
  have centers (s i : ℕ) (hs : s < 2) (hi : 6 ≤ i) (hj : i < 2*m+7) :
      f s ≠ f i := valid _ _ hj (by unfold edge; omega)
  have step (i : ℕ) (hi : 6 ≤ i) (hj : i+2 < 2*m+7) : f i = f (i+2) := by
    apply four_forced (f 0) (f 1) (f (i+1)) _ _ h01 <;>
      first | (apply centers <;> omega) | (apply valid <;> first | omega | (unfold edge; omega))
  have evenPath : ∀ j ≤ m, f 6 = f (6+2*j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      exact (ih (by omega)).trans (by convert step (6+2*j) (by omega) (by omega) using 2 <;> omega)
  have en : f 6 = f (2*m+6) := by simpa [Nat.add_comm] using evenPath m le_rfl
  apply four_exhaust (f 2) (f 3) (f 4) (f 5) (f 6) <;>
    first | (apply valid <;> first | omega | (unfold edge; omega)) | (rw [en]; apply valid <;> first | omega | (unfold edge; omega))

def Cert (m u v : ℕ) := ∃ f : ℕ → ℕ, (∀ x, f x < 4) ∧
    ∀ x y, y < 2*m+7 → edge m x y → f x = f y → x = u ∧ y = v

set_option maxHeartbeats 900000 in
theorem cert_centers (m : ℕ) (hm : 1 ≤ m) : Cert m 0 1 := by
  let color (x : ℕ) := if x<2 then 3 else if x<6 then x-2 else if x=2*m+6 then 2 else x%2
  refine ⟨color, ?_, ?_⟩
  · intro x
    dsimp only [color]
    split_ifs <;> omega
  · intro x y hy he h
    unfold edge at he
    dsimp only [color] at h
    split_ifs at h <;> omega

set_option maxHeartbeats 900000 in
theorem cert_pathEdge (m u : ℕ) (hu : 6 ≤ u) (hv : u+1 < 2*m+7) : Cert m u (u+1) := by
  let color (x : ℕ) := if x<2 then x+2 else if x<6 then x-2 else if x≤u then x%2 else (x+1)%2
  refine ⟨color, ?_, ?_⟩
  · intro x
    dsimp only [color]
    split_ifs <;> omega
  · intro x y hy he h
    unfold edge at he
    dsimp only [color] at h
    split_ifs at h <;> omega

set_option maxHeartbeats 900000 in
theorem cert_centerPath (m u v : ℕ) (hm : 1 ≤ m) (hu : u<2) (hv : 6≤v) (hv' : v<2*m+7) : Cert m u v := by
  let color (x : ℕ) := if x<2 then x+2 else if x<6 then ((if v=6 then u+2 else 0)+(x-2))%4 else if x=v then u+2 else if x<v then x%2 else (x+1)%2
  refine ⟨color, ?_, ?_⟩
  · intro x
    dsimp only [color]
    split_ifs <;> omega
  · intro x y hy he h
    unfold edge at he
    dsimp only [color] at h
    split_ifs at h <;> omega

set_option maxHeartbeats 900000 in
theorem cert_clique (m u v : ℕ) (hu : 2≤u) (hv : u<v) (hv' : v<6) : Cert m u v := by
  let color (x : ℕ) := if x<2 then x+2 else if x<6 then (if x=v then u else if v<x then x-1 else x)-1 else x%2
  refine ⟨color, ?_, ?_⟩
  · intro x
    dsimp only [color]
    split_ifs <;> omega
  · intro x y hy he h
    unfold edge at he
    dsimp only [color] at h
    split_ifs at h <;> omega

set_option maxHeartbeats 900000 in
theorem cert_link (m u v : ℕ) (hu : 2≤u) (hu' : u<6) (hv : (u=2 ∧ v=2*m+6) ∨ (3≤u ∧ v=6)) : Cert m u v := by
  let color (x : ℕ) := if x<2 then x+2 else if x<6 then (x+4-u)%4 else x%2
  refine ⟨color, ?_, ?_⟩
  · intro x
    dsimp only [color]
    split_ifs <;> omega
  · intro x y hy he h
    unfold edge at he
    dsimp only [color] at h
    split_ifs at h <;> omega

theorem cert {m u v : ℕ} (hm : 1 ≤ m) (hv : v < 2*m+7) (he : edge m u v) : Cert m u v := by
  obtain ⟨lt,h⟩ := he
  rcases h with ⟨rfl,rfl⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨rfl,rfl⟩ | ⟨a,b,rfl⟩ | ⟨a,rfl⟩
  · exact cert_centers m hm
  · exact cert_clique m u v a lt b
  · exact cert_centerPath m u v hm a b hv
  · exact cert_link m 2 _ (by decide) (by decide) (Or.inl ⟨rfl,rfl⟩)
  · exact cert_link m u 6 (by omega) b (Or.inr ⟨a,rfl⟩)
  · exact cert_pathEdge m u a hv

theorem off {m : ℕ} (hm : 1 ≤ m) {u v : V m} (he : (graph m).Adj u v) :
    ∃ f : V m → Fin 4, ∀ x y, (graph m).Adj x y → f x = f y →
      (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  wlog h : edge m u v generalizing u v
  · obtain ⟨f,hf⟩ := this he.symm (he.resolve_left h)
    exact ⟨f, fun x y hxy eq => (hf x y hxy eq).symm⟩
  obtain ⟨g,hs,hg⟩ := cert hm v.isLt h
  refine ⟨fun x => ⟨g x, hs x⟩, ?_⟩
  rintro x y (hxy|hyx) eq
  · obtain ⟨a,b⟩ := hg x y y.isLt hxy (congrArg Fin.val eq)
    exact Or.inl ⟨Fin.ext a, Fin.ext b⟩
  · obtain ⟨a,b⟩ := hg y x x.isLt hyx (congrArg Fin.val eq.symm)
    exact Or.inr ⟨Fin.ext b, Fin.ext a⟩

theorem incident (m : ℕ) (x : V m) : ∃ y, (graph m).Adj x y := by
  have adj (j : ℕ) (hj : j < 2*m+7) (h : edge m x j ∨ edge m j x) :
      ∃ y, (graph m).Adj x y := ⟨⟨j,hj⟩,h⟩
  by_cases h : x.val = 0
  · exact adj 1 (by omega) (by unfold edge; omega)
  by_cases h' : x.val < 2 ∨ 6 ≤ x.val
  · exact adj 0 (by omega) (by unfold edge; omega)
  by_cases h'' : x.val = 2
  · exact adj 3 (by omega) (by unfold edge; omega)
  exact adj 2 (by omega) (by unfold edge; omega)

theorem critical (m : ℕ) (hm : 1 ≤ m) : Critical (graph m) 5 := by
  refine ⟨colfive m, notfour m, ?_, ?_⟩
  · intro v
    obtain ⟨u,hu⟩ := incident m v
    obtain ⟨f,hf⟩ := off hm hu
    refine ⟨Coloring.mk (fun x => f x.val) ?_⟩
    intro x y hxy eq
    rcases hf x y hxy eq with h|h
    · exact x.property h.1
    · exact y.property h.2
  · intro H hH
    obtain ⟨x,y,hg,hh⟩ : ∃ x y, (graph m).Adj x y ∧ ¬ H.Adj x y := by
      by_contra! h
      exact hH.not_ge (fun x y hxy => h x y hxy)
    obtain ⟨f,hf⟩ := off hm hg
    refine ⟨Coloring.mk f ?_⟩
    intro a b hab eq
    rcases hf a b (hH.le hab) eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hh hab
    · exact hh hab.symm

theorem connected (m : ℕ) (hm : 1 ≤ m) : (graph m)ᶜ.Connected := by
  let c (j : ℕ) (hj : j < 2*m+7) : V m := ⟨j,hj⟩
  have reach (x : V m) : (graph m)ᶜ.Reachable x (c 0 (by omega)) := by
    have step (x y : V m) (h : x.val ≠ y.val) (hn : ¬ edge m x y ∧ ¬ edge m y x) :
        (graph m)ᶜ.Reachable x y := Adj.reachable ⟨fun he => h (congrArg Fin.val he), not_or_intro hn.1 hn.2⟩
    by_cases hx : x.val = 0
    · have he : x = c 0 (by omega) := Fin.ext hx
      rw [he]
    by_cases hy : 2 ≤ x.val ∧ x.val < 6
    · apply step <;> dsimp only [c,edge] <;> omega
    by_cases hz : x.val = 6
    · exact (step x (c 2 (by omega)) (by dsimp [c]; omega) (by dsimp [c,edge]; omega)).trans
        (step _ _ (by dsimp [c]; omega) (by dsimp [c,edge]; omega))
    exact (step x (c 3 (by omega)) (by dsimp [c]; omega) (by dsimp [c,edge]; omega)).trans
      (step _ _ (by dsimp [c]; omega) (by dsimp [c,edge]; omega))
  exact ⟨fun x y => (reach x).trans (reach y).symm⟩

theorem bound (m : ℕ) (C : (graph m).Coloring (Fin 5)) :
    ∃ a b, a ≠ b ∧ OMA.S_mo_333362.between (graph m) C a b ≤ 36 := by
  classical
  let c (j : ℕ) (hj : j < 2*m+7) : V m := ⟨j,hj⟩
  let p := c 0 (by omega)
  let q := c 1 (by omega)
  have hpq : (graph m).Adj p q := Or.inl ⟨Nat.zero_lt_one, Or.inl ⟨rfl,rfl⟩⟩
  refine ⟨C p, C q, C.valid hpq, ?_⟩
  let s := Finset.Iio (c 6 (by omega))
  have hs : s.card = 6 := Fin.card_Iio _
  have sub : (Finset.univ.filter (fun z : V m × V m =>
      C z.1 = C p ∧ C z.2 = C q ∧ (graph m).Adj z.1 z.2)) ⊆ s ×ˢ s := by
    intro z hz
    obtain ⟨h1,h2,-⟩ := (Finset.mem_filter.mp hz).2
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_Iio.mpr
      change z.1.val < 6
      by_contra! h
      exact C.valid (show (graph m).Adj p z.1 from Or.inl (by change edge m 0 z.1; unfold edge; omega)) h1.symm
    · apply Finset.mem_Iio.mpr
      change z.2.val < 6
      by_contra! h
      exact C.valid (show (graph m).Adj q z.2 from Or.inl (by change edge m 1 z.2; unfold edge; omega)) h2.symm
  simpa only [OMA.S_mo_333362.between, Finset.card_product, hs] using Finset.card_le_card sub

end CriticalFamily

open CriticalFamily in
theorem OMA.solution : type_of% @OMA.S_mo_333362.main := by
  intro h
  obtain ⟨n₀,hh⟩ := h 5 (by norm_num) (1/2) (by norm_num)
  let m := n₀+400
  have hm : 1 ≤ m := by dsimp [m]; omega
  obtain ⟨C,hC⟩ := hh (V m) (graph m) (by simp [V,m]; omega) (critical m hm) (connected m hm)
  obtain ⟨a,b,hab,hb⟩ := bound m C
  have he := hC a b hab
  simp only [V, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at he
  have hx : (OMA.S_mo_333362.between (graph m) C a b : ℝ) ≤ 36 := by exact_mod_cast hb
  have hmreal : (400 : ℝ) ≤ m := by exact_mod_cast (show 400 ≤ m by dsimp [m]; omega)
  linarith
