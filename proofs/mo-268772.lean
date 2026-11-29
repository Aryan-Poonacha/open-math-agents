import OMAStatements.S_mo_268772

namespace LoopTower
open Set Filter OMA.S_mo_268772
open scoped Topology unitInterval
noncomputable section
abbrev E := ℕ → ℝ
structure X where
  data : E × E
  bounded : ∃ m, ∀ j, m ≤ j → data.2 j = 0
abbrev S (m : ℕ) := {z : E × E // ∀ j, m ≤ j → z.2 j = 0}
def inc (m : ℕ) (z : S m) : X := ⟨z.val,m,z.property⟩
instance : TopologicalSpace X := ⨆ m, TopologicalSpace.coinduced (inc m) inferInstance
theorem opens {s : Set X} : IsOpen s ↔ ∀ m, IsOpen (inc m ⁻¹' s) := isOpen_iSup_iff
theorem ci (m : ℕ) : Continuous (inc m) := ⟨fun _ hs => opens.mp hs m⟩
theorem raw : Continuous X.data := ⟨fun _ hs => opens.mpr fun _ => hs.preimage continuous_subtype_val⟩
instance : T2Space X := T2Space.of_injective_continuous (fun a b he => by cases a; cases b; cases he; rfl) raw
def A (m : ℕ) : Set X := {z | ∀ j, m ≤ j → z.data.2 j = 0}
theorem increasing : Monotone A := fun _ _ h _ hx j hj => hx j (h.trans hj)
theorem unionA : (⋃ m, A m) = univ := eq_univ_of_forall fun x =>
  let ⟨m,h⟩ := x.bounded; mem_iUnion.mpr ⟨m,h⟩
theorem final_top (s : Set X) :
    IsOpen s ↔ ∀ m, IsOpen ((fun z : A m => (z:X)) ⁻¹' s) := by
  refine ⟨fun h _ => h.preimage continuous_subtype_val,fun h => opens.mpr fun m => ?_⟩
  let g : S m → A m := fun z => ⟨inc m z,z.property⟩
  have cg : Continuous g := (ci m).subtype_mk _
  exact (h m).preimage cg

def o : X := ⟨(0,0),0,by simp⟩
def left (x : E) : X := inc 0 ⟨(x,0),by simp⟩
def right (j : ℕ) (r : ℝ) : X := inc (j+1) ⟨(0,Pi.single j r),by
  intro i hi; simp [show i≠j by omega]⟩
theorem cLeft : Continuous left := (ci 0).comp ((continuous_id.prodMk continuous_const).subtype_mk _)
theorem cRight (j : ℕ) : Continuous (right j) := by
  apply (ci (j+1)).comp
  apply Continuous.subtype_mk
  apply continuous_const.prodMk
  apply continuous_pi
  intro i
  simp only [Pi.single_apply]; split <;> fun_prop
theorem right0 (j : ℕ) : right j 0 = o := by
  unfold right inc o; simp
def bump (t : unitInterval) : ℝ := 4*(t:ℝ)*(1-(t:ℝ))
theorem cbump : Continuous bump := by unfold bump; fun_prop
def α (x : E) : Path o o where
  toFun t := left (bump t • x)
  continuous_toFun := cLeft.comp (cbump.smul continuous_const)
  source' := by simp [bump]; rfl
  target' := by simp [bump]; rfl
def β (j : ℕ) (r : ℝ) : Path o o where
  toFun t := right j (bump t * r)
  continuous_toFun := (cRight j).comp (cbump.mul continuous_const)
  source' := by simp [bump,right0]
  target' := by simp [bump,right0]
theorem ca : Continuous α := Path.continuous_uncurry_iff.mp (cLeft.comp ((cbump.comp continuous_snd).smul continuous_fst))
theorem cb (j : ℕ) : Continuous (β j) := Path.continuous_uncurry_iff.mp ((cRight j).comp
  ((cbump.comp continuous_snd).mul continuous_fst))

def quarter : unitInterval := ⟨1/4,by constructor <;> norm_num⟩
def threeQuarters : unitInterval := ⟨3/4,by constructor <;> norm_num⟩
def score (p : Path o o) (j : ℕ) : ℝ := (p quarter).data.1 j * (p threeQuarters).data.2 j
def W : Set (Path o o) := {p | ∀ j, score p j < 1}
theorem cs (j : ℕ) : Continuous (fun p => score p j) := by
  have c (t : unitInterval) : Continuous (fun p : Path o o => p t) := continuous_eval_const t
  exact ((continuous_apply j).comp (raw.comp (c quarter)).fst).mul
    ((continuous_apply j).comp (raw.comp (c threeQuarters)).snd)
theorem stageW (m : ℕ) : IsOpen ((fun p : stageLoops (A m) o => (p:Path o o)) ⁻¹' W) := by
  let s := fun j : Fin m => {p : stageLoops (A m) o | score p.val j < 1}
  have eqn : (fun p : stageLoops (A m) o => (p:Path o o)) ⁻¹' W = ⋂ j, s j := by
    ext p; simp only [mem_iInter,mem_preimage]
    constructor
    · intro h j; exact h j.val
    · intro h j; by_cases hj : j < m
      · exact h ⟨j,hj⟩
      · have hz := p.property threeQuarters j (le_of_not_gt hj)
        simp [score,hz]
  rw [eqn]; exact isOpen_iInter_of_finite fun j => isOpen_lt ((cs j).comp continuous_subtype_val) continuous_const

theorem sample (x : E) (j : ℕ) (r : ℝ) : score ((α x).trans (β j r)) j = x j*r := by
  unfold score
  rw [Path.trans_apply,Path.trans_apply]
  norm_num [quarter,threeQuarters,α,β,bump,left,right,inc]

theorem not_open : ¬ IsOpen W := by
  intro ho
  let F : E × Path o o → Path o o := fun z => (α z.1).trans z.2
  have cf : Continuous F := (ca.comp continuous_fst).path_trans continuous_snd
  have beta0 (j : ℕ) : β j 0 = Path.refl o := by ext t; change right j (_*0) = o; simp [right0]
  have zero : F (0,Path.refl o) ∈ W := by
    intro j
    change score ((α 0).trans (Path.refl o)) j < 1
    rw [← beta0 j,sample]; norm_num
  have nb := (ho.preimage cf).mem_nhds zero
  rw [nhds_prod_eq] at nb
  obtain ⟨U,hU,V,hV,huv⟩ := mem_prod_iff.mp nb
  rw [nhds_pi,Filter.mem_pi'] at hU
  obtain ⟨s,t,ht,hs⟩ := hU
  obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset s
  have free (r : ℝ) : Pi.single j r ∈ U := by
    apply hs; intro i hi
    have ne : i≠j := fun e => hj (e ▸ hi)
    simpa [Pi.single_apply,ne] using mem_of_mem_nhds (ht i)
  have small : ∀ᶠ r in 𝓝[>] (0:ℝ), β j r ∈ V :=
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0) ((cb j).continuousAt (beta0 j ▸ hV))
  have positive : ∀ᶠ r in 𝓝[>] (0:ℝ), 0<r := self_mem_nhdsWithin
  obtain ⟨r,hr,hrV⟩ := (positive.and small).exists
  have bad := (huv (show (Pi.single j r⁻¹,β j r) ∈ U ×ˢ V from ⟨free _,hrV⟩) : F _ ∈ W) j
  change score ((α (Pi.single j r⁻¹)).trans (β j r)) j < 1 at bad
  rw [sample,Pi.single_eq_same,inv_mul_cancel₀ hr.ne'] at bad
  exact (lt_irrefl _ bad)
end
end LoopTower

open LoopTower in
theorem OMA.solution : type_of% @OMA.S_mo_268772.main := by
  intro h
  have hw := (h X A increasing unionA (fun _ => inferInstance) final_top o (by intro j hj; rfl)).2
  exact not_open ((hw W).mpr stageW)
