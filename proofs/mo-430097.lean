import OMAStatements.S_mo_430097
open Filter Topology

def DX : Type := ℝ
instance : TopologicalSpace DX := ⊥
instance : DiscreteTopology DX := ⟨rfl⟩

theorem clopen_coe {Y : Type} [TopologicalSpace Y] [DiscreteTopology Y] (y : Y) :
    IsClopen ({(y : OnePoint Y)} : Set (OnePoint Y)) := by
  refine ⟨isClosed_singleton, ?_⟩
  have h := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_discrete ({y} : Set Y))
  rwa [Set.image_singleton] at h

noncomputable def bump {Y : Type} [TopologicalSpace Y] [DiscreteTopology Y] (y : Y) :
    C(OnePoint Y, ℝ) where
  toFun := Set.indicator ({(y : OnePoint Y)} : Set (OnePoint Y)) (fun _ => 1)
  continuous_toFun := by
    refine continuous_indicator ?_ continuousOn_const
    rw [(clopen_coe y).frontier_eq]
    simp

theorem bump_self {Y : Type} [TopologicalSpace Y] [DiscreteTopology Y] (y : Y) :
    bump y (y : OnePoint Y) = 1 := by
  simp [bump]

theorem bump_infty {Y : Type} [TopologicalSpace Y] [DiscreteTopology Y] (y : Y) :
    bump y OnePoint.infty = 0 := by
  simp [bump, OnePoint.infty_ne_coe]

theorem bump_range {Y : Type} [TopologicalSpace Y] [DiscreteTopology Y] (y : Y)
    (b : OnePoint Y) : 0 ≤ bump y b ∧ bump y b ≤ 1 := by
  show 0 ≤ Set.indicator ({(y : OnePoint Y)} : Set (OnePoint Y)) (fun _ => (1 : ℝ)) b ∧
    Set.indicator ({(y : OnePoint Y)} : Set (OnePoint Y)) (fun _ => (1 : ℝ)) b ≤ 1
  classical
  rw [Set.indicator_apply]
  split_ifs <;> norm_num

theorem fin_small {Y : Type} [TopologicalSpace Y] [DiscreteTopology Y] (F : OnePoint Y → ℝ)
    (hF : Continuous F) (h : 1 ≤ F OnePoint.infty) :
    {y : Y | ¬ (1 / 2 < F (y : OnePoint Y))}.Finite := by
  have hop : IsOpen {b : OnePoint Y | 1 / 2 < F b} := isOpen_lt continuous_const hF
  have hmem : (OnePoint.infty : OnePoint Y) ∈ {b : OnePoint Y | 1 / 2 < F b} := by
    show (1 : ℝ) / 2 < F _
    linarith
  exact ((OnePoint.isOpen_iff_of_mem hmem).mp hop).2.finite_of_discrete

abbrev KK : Type := OnePoint DX × OnePoint ℕ

abbrev II : Type :=
  {φ : C(KK, ℝ) // (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ φ (OnePoint.infty, OnePoint.infty) = 0}

instance : IsDirected II (· ≤ ·) :=
  ⟨fun a b => ⟨⟨a.1 ⊔ b.1, fun x => by
      rw [ContinuousMap.sup_apply]
      exact ⟨le_sup_of_le_left (a.2.1 x).1, sup_le (a.2.1 x).2 (b.2.1 x).2⟩, by
      rw [ContinuousMap.sup_apply, a.2.2, b.2.2, sup_idem]⟩,
    show a.1 ≤ a.1 ⊔ b.1 from le_sup_left, show b.1 ≤ a.1 ⊔ b.1 from le_sup_right⟩⟩

instance : Nonempty II := ⟨⟨0, fun _ => by simp, by simp⟩⟩

noncomputable def phiN (n : ℕ) : II :=
  ⟨(bump n).comp ⟨Prod.snd, continuous_snd⟩, fun x => bump_range n x.2, bump_infty n⟩

noncomputable def psiX (x : DX) : II :=
  ⟨(bump x).comp ⟨Prod.fst, continuous_fst⟩, fun y => bump_range x y.1, bump_infty x⟩

theorem OMA.solution : type_of% @OMA.S_mo_430097.main := by
  intro H
  have hU : IsOpen {p : KK | p.2 ≠ OnePoint.infty} :=
    (isClosed_singleton (x := (OnePoint.infty : OnePoint ℕ))).isOpen_compl.preimage continuous_snd
  have hV : IsOpen {p : KK | p.1 ≠ OnePoint.infty} :=
    (isClosed_singleton (x := (OnePoint.infty : OnePoint DX))).isOpen_compl.preimage continuous_fst
  obtain ⟨P, Q, _, _, g, h, -, -, -, -, -, -, -, -, hgU, hhV, hsum, hcov⟩ :=
    H KK _ _ hU hV II (fun i => i.1) (fun _ _ hab => hab) (fun i x => i.2.1 x)
      (fun i x hx => by
        rw [Set.mem_union, not_or] at hx
        have h2 : x.2 = OnePoint.infty := not_not.mp hx.1
        have h1 : x.1 = OnePoint.infty := not_not.mp hx.2
        have hx' : x = (OnePoint.infty, OnePoint.infty) := Prod.ext h1 h2
        rw [hx']
        exact i.2.2)
  have hp : ∀ n : ℕ, ∃ p, 1 ≤ g p (OnePoint.infty, (n : OnePoint ℕ)) := by
    intro n
    obtain ⟨p, q, hpq⟩ := hcov (phiN n)
    have h1 := hpq (OnePoint.infty, (n : OnePoint ℕ))
    have h2 : h q (OnePoint.infty, (n : OnePoint ℕ)) = 0 := hhV q _ (fun hc => hc rfl)
    have h3 : (phiN n).1 (OnePoint.infty, (n : OnePoint ℕ)) = 1 := bump_self n
    rw [h2, add_zero] at h1
    exact ⟨p, h3 ▸ h1⟩
  choose p hp1 using hp
  have hfin : ∀ n : ℕ, {x : DX | ¬ (1 / 2 < g (p n) ((x : OnePoint DX), (n : OnePoint ℕ)))}.Finite :=
    fun n => fin_small (fun y => g (p n) (y, (n : OnePoint ℕ))) (by fun_prop) (hp1 n)
  obtain ⟨x, hx⟩ : ∃ x : DX, ∀ n : ℕ, 1 / 2 < g (p n) ((x : OnePoint DX), (n : OnePoint ℕ)) := by
    by_contra hc
    rw [not_exists] at hc
    have hcount : (⋃ n : ℕ, {x : DX | ¬ (1 / 2 < g (p n) ((x : OnePoint DX), (n : OnePoint ℕ)))}).Countable :=
      Set.countable_iUnion fun n => (hfin n).countable
    have huniv : (Set.univ : Set DX) ⊆
        ⋃ n : ℕ, {x : DX | ¬ (1 / 2 < g (p n) ((x : OnePoint DX), (n : OnePoint ℕ)))} := by
      intro x _
      obtain ⟨n, hn⟩ := not_forall.mp (hc x)
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    exact Cardinal.not_countable_real (hcount.mono huniv)
  obtain ⟨p', q', hpq⟩ := hcov (psiX x)
  have h1 := hpq ((x : OnePoint DX), OnePoint.infty)
  have h2 : g p' ((x : OnePoint DX), OnePoint.infty) = 0 := hgU p' _ (fun hc => hc rfl)
  have h3 : (psiX x).1 ((x : OnePoint DX), OnePoint.infty) = 1 := bump_self x
  rw [h2, zero_add] at h1
  have h4 : 1 ≤ h q' ((x : OnePoint DX), OnePoint.infty) := h3 ▸ h1
  have hfin2 := fin_small (fun m => h q' ((x : OnePoint DX), m)) (by fun_prop) h4
  obtain ⟨n, hn⟩ := hfin2.infinite_compl.nonempty
  have h5 : 1 / 2 < h q' ((x : OnePoint DX), (n : OnePoint ℕ)) := not_not.mp hn
  have h6 := hsum (p n) q' ((x : OnePoint DX), (n : OnePoint ℕ))
  linarith [hx n]
