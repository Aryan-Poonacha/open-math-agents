import OMAStatements.S_mo_176075

open Filter Topology Set
open OMA.S_mo_176075

noncomputable section
namespace TwoStepExample

abbrev C := ZMod 2
abbrev A := ℕ →₀ C
abbrev W := ℕ → C

local instance : TopologicalSpace A := ⊥
local instance : DiscreteTopology A := ⟨rfl⟩

def pair (a : A) (w : W) : C := a.sum (fun i b ↦ b * w i)

lemma pair_add (a b : A) (w : W) : pair (a+b) w = pair a w + pair b w := by
  unfold pair
  apply Finsupp.sum_add_index' <;> intros <;> simp [add_mul]

lemma pair_plus (a : A) (w v : W) : pair a (w+v) = pair a w + pair a v := by
  simp [pair,Finsupp.sum, mul_add,Finset.sum_add_distrib]

lemma pair_neg (a : A) (w : W) : pair (-a) w = -pair a w := by
  have h := pair_add (-a) a w
  simp [pair] at h
  apply eq_neg_of_add_eq_zero_left
  exact h.symm

lemma pair_minus (a : A) (w : W) : pair a (-w) = -pair a w := by
  simp [pair,Finsupp.sum]

lemma cont_pair : Continuous (fun z : A × W ↦ pair z.1 z.2) := by
  apply continuous_prod_of_discrete_left.mpr
  intro a
  change Continuous (fun w : W ↦ ∑ i ∈ a.support, a i * w i)
  exact continuous_finsetSum _ (fun i _ ↦ (continuous_of_discreteTopology : Continuous (fun t : C ↦ a i * t)).comp (continuous_apply i))

structure H where
  a : A
  w : W
  c : C

lemma extH {x y : H} (ha : x.a = y.a) (hw : x.w = y.w) (hc : x.c = y.c) : x=y := by
  cases x; cases y; congr

def mul (x y : H) : H := ⟨x.a+y.a,x.w+y.w,x.c+y.c+pair x.a y.w⟩
def inv (x : H) : H := ⟨-x.a,-x.w,-x.c+pair x.a x.w⟩

instance : Group H where
  mul := mul
  one := ⟨0,0,0⟩
  inv := inv
  mul_assoc x y z := by
    change mul (mul x y) z = mul x (mul y z)
    apply extH <;> simp only [mul,pair_add,pair_plus] <;> abel
  one_mul x := by change mul ⟨0,0,0⟩ x = x; apply extH <;> simp [mul,pair]
  mul_one x := by change mul x ⟨0,0,0⟩ = x; apply extH <;> simp [mul,pair]
  inv_mul_cancel x := by
    change mul (inv x) x = ⟨0,0,0⟩
    apply extH <;> simp only [mul,inv,pair_neg] <;> abel

def coords (x : H) : A × W × C := (x.a,x.w,x.c)
instance : TopologicalSpace H := .induced coords inferInstance

lemma emb : Topology.IsEmbedding coords :=
  ⟨⟨rfl⟩, fun x y h ↦ extH (congrArg Prod.fst h)
    (congrArg (fun t ↦ t.2.1) h) (congrArg (fun t ↦ t.2.2) h)⟩

instance : T2Space H := emb.t2Space

lemma ca : Continuous H.a := emb.continuous.fst
lemma cw : Continuous H.w := emb.continuous.snd.fst
lemma cc : Continuous H.c := emb.continuous.snd.snd

instance : IsTopologicalGroup H where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    exact ((ca.comp continuous_fst).add (ca.comp continuous_snd)).prodMk
      (((cw.comp continuous_fst).add (cw.comp continuous_snd)).prodMk
        (((cc.comp continuous_fst).add (cc.comp continuous_snd)).add
          (cont_pair.comp ((ca.comp continuous_fst).prodMk (cw.comp continuous_snd)))))
  continuous_inv := by
    apply continuous_induced_rng.mpr
    exact ca.neg.prodMk (cw.neg.prodMk (cc.neg.add (cont_pair.comp (ca.prodMk cw))))

lemma conj (g x : H) : g*x*g⁻¹ =
    ⟨x.a,x.w,x.c+pair g.a x.w-pair x.a g.w⟩ := by
  change mul (mul g x) (inv g) = _
  apply extH <;> simp only [mul,inv,pair_minus,pair_add] <;> abel

def spike (i : ℕ) : W := fun j ↦ if j = i then 1 else 0
def pt (i : ℕ) (c : C) : H := ⟨0,spike i,c⟩
def center (c : C) : H := ⟨0,0,c⟩
def shift (i : ℕ) : H := ⟨Finsupp.single i 1,0,0⟩

lemma conjugate_spike (i : ℕ) : shift i * pt i 0 * (shift i)⁻¹ = pt i 1 := by
  rw [conj]
  simp [shift,pt,spike,pair,Finsupp.sum_single_index]

lemma cv (c : C) : Tendsto (fun i ↦ pt i c) atTop (𝓝 (center c)) := by
  apply emb.isInducing.tendsto_nhds_iff.mpr
  apply Filter.Tendsto.prodMk_nhds tendsto_const_nhds
  apply Filter.Tendsto.prodMk_nhds _ tendsto_const_nhds
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop j] with i hi
  simp [coords,pt,center,spike,hi.ne]

lemma central_mem : center 1 ∈ K H := by
  rintro ⟨U,V,hU,hV,hu,hv,hd,_,hi⟩
  have hV' := (cv 0).eventually (hV.mem_nhds (show center 0 ∈ V from hv))
  obtain ⟨i, hiU, hiV⟩ := (((cv 1).eventually (hU.mem_nhds hu)).and hV').exists
  exact Set.disjoint_left.mp hd hiU ((conjugate_spike i) ▸ hi (shift i) (pt i 0) hiV)

def near : Set H := {x | x.a = 0 ∧ x.c = 0}
lemma open_near : IsOpen near :=
  ((isOpen_discrete ({0} : Set A)).preimage ca).inter ((isOpen_discrete ({0} : Set C)).preimage cc)

lemma isolated : K H ∩ near = {1} := by
  ext x
  constructor
  · rintro ⟨hx,ha,hc⟩
    apply extH ha _ hc
    change x.w = 0
    funext i
    change x.w i = 0
    by_contra h
    have cf := (continuous_apply i).comp cw
    apply hx
    refine ⟨{y | y.w i ≠ 0},{y | y.w i = 0},(isOpen_discrete {v : C | v ≠ 0}).preimage cf,
      (isOpen_discrete ({0} : Set C)).preimage cf,h,rfl,?_,?_,?_⟩
    · exact Set.disjoint_left.mpr (fun y hy hz ↦ hy hz)
    all_goals intro g y hy; rw [conj]; exact hy
  · rintro (rfl : x = 1)
    refine ⟨?_,rfl,rfl⟩
    rintro ⟨U,V,_,_,hu,hv,hd,_⟩
    exact Set.disjoint_left.mp hd hu hv

end TwoStepExample

open TwoStepExample

theorem OMA.solution : type_of% @OMA.S_mo_176075.main := by
  refine ⟨H,inferInstance,inferInstance,inferInstance,inferInstance,?_,near,
    open_near.mem_nhds ⟨rfl,rfl⟩,isolated⟩
  intro h
  have hm := central_mem
  rw [h,Set.mem_singleton_iff] at hm
  have : (1 : C) = 0 := congrArg H.c hm
  exact one_ne_zero this

end
