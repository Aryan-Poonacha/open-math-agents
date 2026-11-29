import OMAStatements.S_mo_160258
open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_160258
open scoped Topology ENNReal

namespace RandomRead

abbrev Input := unitInterval × Bool
abbrev State := ℕ → Bool
abbrev Sequence := ℕ → Input

noncomputable abbrev coin := uniformOn (univ : Set Bool)
noncomputable abbrev noise := (volume : Measure unitInterval).prod coin
noncomputable abbrev law := Measure.infinitePi (fun _ : ℕ ↦ noise)

noncomputable def address (t : Input) : ℕ := ⌊((t.1 : ℝ))⁻¹⌋₊

lemma measurable_address : Measurable address := by unfold address; fun_prop

/-- Copy a bit into the observation cell, insert today's bit, and shift the tape. -/
noncomputable def step (t : Input) (x : State) : State
  | 0 => x (address t + 1)
  | 1 => t.2
  | n + 2 => x (n + 1)

lemma continuous_step (t : Input) : Continuous (step t) := by
  apply continuous_pi
  intro i
  rcases i with _|(_|i)
  · exact continuous_apply _
  · exact continuous_const
  · exact continuous_apply _

lemma measurable_step : Measurable (fun p : Input × State ↦ step p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro i
  rcases i with _|(_|i)
  · have h : Measurable (fun q : State × ℕ ↦ q.1 (q.2+1)) :=
      measurable_from_prod_countable_left fun n ↦ (measurable_pi_apply (X := fun _ : ℕ ↦ Bool) (n+1))
    exact h.comp (measurable_snd.prodMk (measurable_address.comp measurable_fst))
  · exact measurable_snd.comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

noncomputable def initial (u : Sequence) : State
  | 0 => (u (address (u 0) + 1)).2
  | j + 1 => (u j).2

lemma measurable_initial : Measurable initial := by
  apply measurable_pi_iff.mpr
  intro j
  cases j with
  | zero =>
    have h : Measurable (fun q : Sequence × ℕ ↦ (q.1 (q.2+1)).2) :=
      measurable_from_prod_countable_left fun n ↦ measurable_snd.comp (measurable_pi_apply (X := fun _ : ℕ ↦ Input) (n+1))
    exact h.comp (measurable_id.prodMk (measurable_address.comp (measurable_pi_apply 0)))
  | succ j => exact measurable_snd.comp (measurable_pi_apply j)

lemma initial_rec (u : Sequence) : step (u 0) (initial (fun n ↦ u (n+1))) = initial u := by
  funext i
  rcases i with _|(_|i) <;> rfl

lemma tape (u : Sequence) (x : State) (n r : ℕ) :
    forward step u x n (n+r+1) = x (r+1) := by
  induction n with
  | zero => simp [forward]
  | succ n ih =>
    simpa only [Nat.succ_add, forward, step] using ih

lemma read_old (u : Sequence) (x : State) {n : ℕ} (h : n ≤ address (u n)) :
    forward step u x (n+1) 0 = x ((address (u n) - n) + 1) := by
  change forward step u x n (address (u n)+1) = _
  convert tape u x n (address (u n)-n) using 2
  omega

def flipInput (t : Input) : Input := (t.1, !t.2)
def flipState (x : State) : State := fun i ↦ !(x i)
def flipSeq (u : Sequence) : Sequence := fun i ↦ flipInput (u i)

lemma measurable_flipInput : Measurable flipInput :=
  measurable_fst.prodMk ((measurable_of_countable Bool.not).comp measurable_snd)

lemma flip_initial (u : Sequence) : flipState (initial u) = initial (flipSeq u) := by
  funext j
  cases j <;> rfl

lemma flip_coin : MeasurePreserving Bool.not coin coin := by
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun b ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have he : Bool.not ⁻¹' {b} = {(!b)} := by
    ext x
    cases x <;> cases b <;> simp
  rw [he, uniformOn_univ, uniformOn_univ]
  simp

lemma flip_noise : MeasurePreserving flipInput noise noise :=
  (MeasurePreserving.id volume).prod flip_coin

lemma flip_law : MeasurePreserving flipSeq law law := by
  refine ⟨measurable_pi_iff.mpr fun j ↦ measurable_flipInput.comp (measurable_pi_apply j), ?_⟩
  change law.map (fun u j ↦ flipInput (u j)) = law
  rw [Measure.infinitePi_map_pi _ (fun _ ↦ measurable_flipInput)]
  simp only [flip_noise.map_eq]

noncomputable abbrev rho := law.map initial

lemma flip_rho : MeasurePreserving flipState rho rho := by
  have hf : Measurable flipState := measurable_pi_iff.mpr fun i ↦
    (measurable_of_countable Bool.not).comp (measurable_pi_apply i)
  refine ⟨hf, ?_⟩
  calc
    rho.map flipState = law.map (flipState ∘ initial) := Measure.map_map hf measurable_initial
    _ = law.map (initial ∘ flipSeq) := by rw [show flipState ∘ initial = initial ∘ flipSeq from funext flip_initial]
    _ = (law.map flipSeq).map initial := (Measure.map_map measurable_initial flip_law.measurable).symm
    _ = rho := by rw [flip_law.map_eq]

end RandomRead

namespace RandomRead

noncomputable def threshold (n : ℕ) : unitInterval :=
  ⟨1 / ((n : ℝ) + 1), by constructor <;> first | positivity | apply (div_le_one (by positivity)).mpr; linarith⟩

def small (n : ℕ) : Set Input := Ioc 0 (threshold n) ×ˢ univ

lemma measurable_small (n : ℕ) : MeasurableSet (small n) := measurableSet_Ioc.prod .univ

lemma late_reads : ∀ᵐ u ∂law, ∃ᶠ n in atTop, n ≤ address (u n) := by
  let E (n : ℕ) := (Function.eval n : Sequence → Input) ⁻¹' small n
  have hm (n : ℕ) : MeasurableSet (E n) := measurable_pi_apply n (measurable_small n)
  have h_ind : iIndepFun (fun (n : ℕ) (u : Sequence) ↦ u n) law :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hind : iIndepSet E law := (iIndepSet_iff_meas_biInter hm).mpr fun s ↦
    h_ind.measure_inter_preimage_eq_mul s (fun n _ ↦ measurable_small n)
  have hprob (n : ℕ) : law (E n) = ENNReal.ofReal (1 / ((n : ℝ)+1)) := by
    rw [show law (E n) = noise (small n) from
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ noise) n).measure_preimage (measurable_small n).nullMeasurableSet]
    rw [small, Measure.prod_prod, measure_univ, mul_one, unitInterval.volume_Ioc]
    simp [threshold]
  have hsum : (∑' n, law (E n)) = ∞ := by
    by_contra h
    have hfin := (ENNReal.hasSum_toReal h).summable
    simp only [hprob, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / ((_ : ℕ) + 1 : ℝ))] at hfin
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add, Nat.cast_one] using hfin
  have hae : ∀ᵐ u ∂law, u ∈ limsup E atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hm)).mpr
      (measure_limsup_eq_one hm hind hsum)
  filter_upwards [hae] with u hu
  apply (mem_limsup_iff_frequently_mem.mp hu).mono
  intro n hn
  have hval : 0 < ((u n).1 : ℝ) := hn.1.1
  have hlim : ((u n).1 : ℝ) ≤ 1 / ((n : ℝ)+1) := hn.1.2
  apply Nat.le_floor
  rw [← one_div, le_div_iff₀ hval]
  have ht := (le_div_iff₀ (by positivity : 0 < (n : ℝ)+1)).mp hlim
  nlinarith

end RandomRead

open RandomRead in
theorem OMA.solution : type_of% @OMA.S_mo_160258.main := by
  let : MetricSpace State := PiNat.metricSpace (E := fun _ ↦ Bool)
  let : IsProbabilityMeasure rho := Measure.isProbabilityMeasure_map measurable_initial.aemeasurable
  intro hall
  let M := (rho.prod rho).prod law
  let seen (p : (State × State) × Sequence) := ∀ᶠ n in atTop,
    forward step p.2 p.1.1 n 0 = forward step p.2 p.1.2 n 0
  have hsync := hall State Input noise step continuous_step measurable_step initial measurable_initial
    (ae_of_all _ initial_rec)
  have hseen : ∀ᵐ p ∂M, seen p := by
    filter_upwards [hsync] with p hp
    have hlt := hp.eventually_lt_const (by norm_num : (0:ℝ) < 1)
    filter_upwards [hlt] with n hn
    exact PiNat.apply_eq_of_dist_lt (n := 0) (by simpa using hn) le_rfl
  -- Complementing the first tape preserves its initial law. If both pairs
  -- synchronize, these two initial tapes must eventually show the same bit.
  have hflip := ((flip_rho.prod (MeasurePreserving.id rho)).prod
    (MeasurePreserving.id law)).quasiMeasurePreserving.ae hseen
  have hlate : ∀ᵐ p ∂M, ∃ᶠ n in atTop, n ≤ address (p.2 n) :=
    (measurePreserving_snd : MeasurePreserving Prod.snd M law).quasiMeasurePreserving.ae late_reads
  obtain ⟨p, h1, h2, h3⟩ := (hseen.and (hflip.and hlate)).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp h1
  obtain ⟨K,hK⟩ := eventually_atTop.mp h2
  obtain ⟨n,hn,hold⟩ := frequently_atTop.mp h3 (max N K)
  have ha := hN (n+1) (by omega)
  have hb := hK (n+1) (by omega)
  change forward step p.2 (flipState p.1.1) (n+1) 0 = forward step p.2 p.1.2 (n+1) 0 at hb
  rw [read_old _ _ hold, read_old _ _ hold] at ha hb
  change (!(p.1.1 _)) = p.1.2 _ at hb
  rw [← ha] at hb
  cases hbit : p.1.1 (address (p.2 n) - n + 1) <;> simp [hbit] at hb
