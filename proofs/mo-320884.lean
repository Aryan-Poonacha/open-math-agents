import OMAStatements.S_mo_320884

open Filter Set Topology
namespace DensityUltrafilter

abbrev C := ℕ → Fin 2
def K (G : Ultrafilter ℕ) : Set C := {x | ∀ᶠ i in (G : Filter ℕ), x i = 0}

def flip (n : ℕ) (x : C) : C := fun i ↦ if i < n then x i else 1 - x i

lemma continuous_flip (n : ℕ) : Continuous (flip n) := by
  apply continuous_pi
  intro i
  by_cases h : i < n
  · simpa [flip,h] using (continuous_apply i : Continuous (fun x : C ↦ x i))
  · simpa [flip,h,Function.comp_def] using
      ((continuous_of_discreteTopology : Continuous (fun y : Fin 2 ↦ 1-y)).comp (continuous_apply i))

def flipHomeo (n : ℕ) : C ≃ₜ C where
  toFun := flip n
  invFun := flip n
  left_inv x := by funext i; by_cases h : i < n <;> simp [flip,h]
  right_inv x := by funext i; by_cases h : i < n <;> simp [flip,h]
  continuous_toFun := continuous_flip n
  continuous_invFun := continuous_flip n

lemma flip_mem (G : Ultrafilter ℕ) (hG : (G : Filter ℕ) ≤ atTop) (n : ℕ) (x : C) :
    flip n x ∈ K G ↔ x ∉ K G := by
  change (∀ᶠ i in (G : Filter ℕ), flip n x i = 0) ↔ ¬ ∀ᶠ i in (G : Filter ℕ), x i = 0
  rw [← G.eventually_not]
  apply Filter.eventually_congr
  filter_upwards [(eventually_ge_atTop n).filter_mono hG] with i hi
  simp only [flip, if_neg (not_lt.mpr hi)]
  generalize x i = b
  fin_cases b <;> decide

lemma kernel_nonborel (G : Ultrafilter ℕ) (hG : (G : Filter ℕ) ≤ atTop) :
    ¬ @MeasurableSet C (borel C) (K G) := by
  borelize C
  intro h
  obtain ⟨U, hU, heq⟩ := h.residualEq_isOpen
  have hflip (n : ℕ) : ∀ᶠ x in residual C, (x ∈ U ↔ x ∈ K G) ∧
      (flip n x ∈ U ↔ flip n x ∈ K G) := by
    have h0 : ∀ᶠ x in residual C, x ∈ U ↔ x ∈ K G := by
      filter_upwards [heq] with x hx
      exact (iff_of_eq hx).symm
    exact h0.and ((tendsto_residual_of_isOpenMap (flipHomeo n).continuous (flipHomeo n).isOpenMap).eventually h0)
  rcases U.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · obtain ⟨y,hy⟩ := (dense_of_mem_residual (hflip 0)).nonempty
    have := flip_mem G hG 0 y
    simp at hy
    tauto
  · obtain ⟨_, ⟨z,n,rfl⟩, hz, hzU⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ ↦ Fin 2)).exists_subset_of_mem_open hx hU
    obtain ⟨y,hyd,hy⟩ := (dense_of_mem_residual (hflip n)).inter_open_nonempty
      (PiNat.cylinder z n) (PiNat.isOpen_cylinder _ _ _) ⟨x,hz⟩
    have hfy : flip n y ∈ PiNat.cylinder z n := by
      intro i hi
      simpa [flip,hi] using (PiNat.mem_cylinder_iff.mp hyd i hi)
    exact (flip_mem G hG n y).mp (hy.2.mp (hzU hfy)) (hy.1.mp (hzU hyd))

def block (n : ℕ) := Nat.findGreatest (fun k ↦ (k+1).factorial ≤ n) n

lemma block_ge {j n : ℕ} (h : (j+1).factorial ≤ n) : j ≤ block n :=
  Nat.le_findGreatest (by have := Nat.self_le_factorial (j+1); omega) h

lemma block_start {n : ℕ} (hn : 1 ≤ n) : (block n+1).factorial ≤ n := by
  exact Nat.findGreatest_spec (P := fun k ↦ (k+1).factorial ≤ n) (m := 0) (Nat.zero_le n) (by simpa)

lemma block_mono : Monotone block := by
  intro n m hnm
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [block]
  · exact block_ge ((block_start hn).trans hnm)

lemma block_tendsto : Tendsto block atTop atTop := by
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [eventually_ge_atTop (j+1).factorial] with n hn
  exact block_ge hn

def idx (e n : ℕ) := if block n % 2 = e then block n else block n + 1

lemma idx_eq {n i : ℕ} (hi : i ≤ n) (hb : (block n).factorial ≤ i)
    (hn : 1 ≤ block n) : idx (block n % 2) i = block n := by
  have h1 := block_mono hi
  have h2 : block n - 1 ≤ block i := by
    apply block_ge
    simpa [Nat.sub_add_cancel hn] using hb
  unfold idx
  split <;> omega

def count (x : C) (n : ℕ) := ((Finset.Icc 1 n).filter (fun k ↦ x k = 1)).card
noncomputable def D (x : C) (n : ℕ) : ℝ := (count x n : ℝ) / n
def code (e : ℕ) (x : C) : C := fun i ↦ x (idx e i)

lemma count_small (x : C) {n e : ℕ} (he : block n % 2 = e) (hn : 1 ≤ block n)
    (hx : x (block n) = 0) : count (code e x) n ≤ (block n).factorial := by
  rw [count, ← Finset.card_range (block n).factorial]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hin, hix⟩ := Finset.mem_filter.mp hi
  apply Finset.mem_range.mpr
  by_contra! h
  have := idx_eq (Finset.mem_Icc.mp hin).2 h hn
  simp [code,← he,this,hx] at hix

lemma count_neg (x : C) (n : ℕ) :
    count x n + count (fun i ↦ 1-x i) n = n := by
  have h (i : ℕ) : 1 - x i = 1 ↔ x i ≠ 1 := by generalize x i = b; fin_cases b <;> decide
  simpa [count,h, Nat.card_Icc] using
    (Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 n) (fun i ↦ x i = 1))

lemma limit_zero (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop) (e : ℕ)
    (he : ∀ᶠ n in (F : Filter ℕ), block n % 2 = e) (x : C)
    (hx : ∀ᶠ n in (F : Filter ℕ), x (block n) = 0) :
    Tendsto (D (code e x)) (F : Filter ℕ) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_gt (1/ε)
  filter_upwards [he,hx, ((block_tendsto.mono_left hF).eventually (eventually_ge_atTop (j+1))),
    (eventually_ge_atTop 1).filter_mono hF] with n hen hxn hkn hn
  have hsmall := count_small x hen (by omega) hxn
  have hstart := block_start hn
  rw [Nat.factorial_succ] at hstart
  have hpos := Nat.factorial_pos (block n)
  have hden : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0<n)
  have hh : (1:ℝ)/ε < (block n + 1 : ℕ) := hj.trans_le (by exact_mod_cast (by omega : j ≤ block n + 1))
  rw [div_lt_iff₀ hε] at hh
  have hfac : (0:ℝ) < (block n).factorial := by exact_mod_cast hpos
  have hprod := mul_lt_mul_of_pos_right hh hfac
  have hc : (count (code e x) n : ℝ) ≤ (block n).factorial := by exact_mod_cast hsmall
  have hN : ((block n + 1 : ℕ) : ℝ) * (block n).factorial ≤ n := by exact_mod_cast hstart
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold D; positivity), D, div_lt_iff₀ hden]
  nlinarith [mul_le_mul_of_nonneg_right hN hε.le]

end DensityUltrafilter

open DensityUltrafilter

theorem OMA.solution : type_of% @OMA.S_mo_320884.main := by
  intro F hF hB
  let G := F.map block
  have hG : (G : Filter ℕ) ≤ atTop := block_tendsto.mono_left hF
  have he : ∃ e : ℕ, ∀ᶠ n in (F : Filter ℕ), block n % 2 = e := by
    have h : ∀ᶠ n in (F : Filter ℕ), block n % 2 = 0 ∨ block n % 2 = 1 :=
      .of_forall (fun n ↦ by omega)
    rcases F.eventually_or.mp h with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  obtain ⟨e,he⟩ := he
  have equiv (x : C) : (x ∈ K G) ↔ Tendsto (D (code e x)) (F : Filter ℕ) (𝓝 0) := by
    change (∀ᶠ n in (F : Filter ℕ), x (block n) = 0) ↔ _
    constructor
    · exact limit_zero F hF e he x
    · intro h
      by_contra hn
      have hnx := F.eventually_not.mpr hn
      let y : C := fun i ↦ 1 - x i
      have hy : ∀ᶠ n in (F : Filter ℕ), y (block n) = 0 := by
        filter_upwards [hnx] with n hn
        change 1-x (block n) = 0
        generalize x (block n) = b at *
        fin_cases b <;> simp_all
      have hs := h.add (limit_zero F hF e he y hy)
      have hsum : (fun n ↦ D (code e x) n + D (code e y) n) =ᶠ[(F : Filter ℕ)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [(eventually_ge_atTop 1).filter_mono hF] with n hn
        have hcard : count (code e x) n + count (code e y) n = n := count_neg _ _
        simp only [D, ← add_div, ← Nat.cast_add, hcard]
        exact div_self (by exact_mod_cast (by omega : n≠0))
      have hzero : Tendsto (fun _ : ℕ ↦ (1:ℝ)) (F : Filter ℕ) (𝓝 0) := by
        simpa using hs.congr' hsum
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hzero)
  have hc : Continuous (code e) := continuous_pi (fun i ↦ continuous_apply (idx e i))
  borelize C
  apply kernel_nonborel G hG
  have hset : K G = code e ⁻¹' {a : C | Tendsto (D a) (F : Filter ℕ) (𝓝 0)} :=
    Set.ext equiv
  rw [hset]
  exact hc.measurable hB
