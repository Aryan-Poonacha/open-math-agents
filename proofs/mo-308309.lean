import OMAStatements.S_mo_308309

namespace OscillatingPlane
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
lemma px (x y : ℝ) : pt x y 0 = x := rfl
lemma py (x y : ℝ) : pt x y 1 = y := rfl
lemma eta (z : Plane) : pt (z 0) (z 1) = z := by
  ext i
  fin_cases i <;> rfl
lemma pt_cont : Continuous (fun w : ℝ × ℝ => pt w.1 w.2) := by
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

noncomputable def wave (D : Set ℝ) (t : ℝ) := Real.cos (Real.pi / infDist t D)

def curve (D : Set ℝ) : Set Plane := {z | z 0 ∈ Icc (0:ℝ) 1 ∧ z 1 ∈ Icc (-1:ℝ) 1 ∧
  (z 0 ∈ D ∨ z 1 = wave D (z 0))}

lemma on_curve (D : Set ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    pt x (wave D x) ∈ curve D := ⟨hx,⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩,Or.inr rfl⟩

lemma compact_curve {D : Set ℝ} (hD : IsCompact D) (hne : D.Nonempty) : IsCompact (curve D) := by
  let box : Set Plane := {z | z 0 ∈ Icc (0:ℝ) 1 ∧ z 1 ∈ Icc (-1:ℝ) 1}
  have hb : IsCompact box := by
    have he : box = (fun w : ℝ × ℝ => pt w.1 w.2) '' (Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) := by
      ext z
      exact ⟨fun h => ⟨(z 0,z 1),h,eta z⟩,fun ⟨w,hw,e⟩ => e ▸ hw⟩
    rw [he]
    exact (isCompact_Icc.prod isCompact_Icc).image pt_cont
  let good : Set Plane := {z | z 0 ∈ D ∨ z 1 = wave D (z 0)}
  have hg : IsClosed good := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    change ¬(_ ∨ _) at hz
    push Not at hz
    have c0 : Continuous (fun z : Plane => z 0) := PiLp.continuous_apply _ _ _
    have c1 : Continuous (fun z : Plane => z 1) := PiLp.continuous_apply _ _ _
    have hc : ContinuousAt (fun z : Plane => wave D (z 0)) z :=
      Real.continuous_cos.continuousAt.comp (continuousAt_const.div
        ((continuous_infDist_pt D).comp c0).continuousAt
        ((hD.isClosed.notMem_iff_infDist_pos hne).mp hz.1).ne')
    have havoid : ∀ᶠ w : Plane in 𝓝 z, w 0 ∉ D :=
      (hD.isClosed.isOpen_compl.preimage c0).mem_nhds hz.1
    filter_upwards [havoid, (c1.continuousAt.sub hc).eventually_ne (sub_ne_zero.mpr hz.2)] with w hw hne'
    exact not_or.mpr ⟨hw,sub_ne_zero.mp hne'⟩
  have he : curve D = box ∩ good := by ext z; exact and_assoc.symm
  rw [he]
  exact hb.inter_right hg

lemma fiber_conn (D : Set ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    IsConnected {z ∈ curve D | z 0 = t} := by
  classical
  by_cases hd : t ∈ D
  · have he : {z ∈ curve D | z 0 = t} = pt t '' Icc (-1:ℝ) 1 := by
      ext z
      constructor
      · rintro ⟨hz,ht'⟩
        exact ⟨z 1,hz.2.1,ht' ▸ eta z⟩
      · rintro ⟨v,hv,rfl⟩
        exact ⟨⟨ht,hv,Or.inl hd⟩,rfl⟩
    rw [he]
    exact (isConnected_Icc (by norm_num)).image _ (pt_cont.comp
      (continuous_const.prodMk continuous_id)).continuousOn
  · have he : {z ∈ curve D | z 0 = t} = {pt t (wave D t)} := by
      ext z
      constructor
      · rintro ⟨hz,ht'⟩
        have h : z 1 = wave D (z 0) := hz.2.2.resolve_left (ht' ▸ hd)
        exact (eta z).symm.trans (by rw [h,ht'])
      · rintro rfl
        exact ⟨on_curve D ht,rfl⟩
    rw [he]
    exact isConnected_singleton

lemma connected_curve {D : Set ℝ} (hc : IsCompact (curve D)) : IsConnected (curve D) := by
  let K := curve D
  let p (z : Plane) := z 0
  have cp : Continuous p := PiLp.continuous_apply _ _ _
  have hit (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ∃ z ∈ K, p z = t :=
    ⟨pt t (wave D t), on_curve D ht,rfl⟩
  refine ⟨⟨pt 0 (wave D 0),on_curve D ⟨le_rfl,zero_le_one⟩⟩,isPreconnected_closed_iff.mpr ?_⟩
  intro U V hU hV hcov hnu hnv
  let A := p '' (K ∩ U)
  let B := p '' (K ∩ V)
  have hmeet := isPreconnected_closed_iff.mp (isPreconnected_Icc (a := (0:ℝ)) (b := 1)) A B
    ((hc.inter_right hU).image cp).isClosed ((hc.inter_right hV).image cp).isClosed
  obtain ⟨t,ht,⟨x,⟨hx,hxu⟩,hx'⟩,⟨y,⟨hy,hyv⟩,hy'⟩⟩ := hmeet (by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := hit t ht
    rcases hcov hz with hu|hv
    · exact Or.inl ⟨z,⟨hz,hu⟩,rfl⟩
    · exact Or.inr ⟨z,⟨hz,hv⟩,rfl⟩) (by
      obtain ⟨x,hx,hu⟩ := hnu
      exact ⟨p x,hx.1, x,⟨hx,hu⟩,rfl⟩) (by
      obtain ⟨x,hx,hv⟩ := hnv
      exact ⟨p x,hx.1,x,⟨hx,hv⟩,rfl⟩)
  obtain ⟨z,hz,hu,hv⟩ := isPreconnected_closed_iff.mp (fiber_conn D ht).2 U V hU hV
    (fun z hz => hcov hz.1) ⟨x,⟨hx,hx'⟩,hxu⟩ ⟨y,⟨hy,hy'⟩,hyv⟩
  exact ⟨z,hz.1,hu,hv⟩

lemma fat : ∃ D : Set ℝ, IsCompact D ∧ D ⊆ Ioo 0 1 ∧
    (∀ t ∈ D, Irrational t) ∧ 1/2 < volume.real D := by
  let S := Ioo (0:ℝ) 1 \ Set.range ((↑) : ℚ → ℝ)
  have hS : MeasurableSet S := measurableSet_Ioo.diff (countable_range _).measurableSet
  have hv : volume S = 1 := by
    rw [show S = _ from rfl, measure_sdiff_null ((countable_range _).measure_zero _), Real.volume_Ioo]
    norm_num
  obtain ⟨D,hs,hc,hm⟩ := hS.exists_lt_isCompact (μ := volume)
    (r := ENNReal.ofReal (1/2)) (by rw [hv]; norm_num)
  refine ⟨D,hc,fun t ht => (hs ht).1,fun t ht => (hs ht).2,?_⟩
  exact (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) hc.measure_ne_top).mp hm

noncomputable def mass (D : Set ℝ) (t : ℝ) : ℝ := volume.real (D ∩ Iic t)

lemma mass_diff {D : Set ℝ} (hd : IsCompact D) {a b : ℝ} (hab : a ≤ b) :
    mass D b - mass D a = volume.real (D ∩ Ioc a b) := by
  have hsub : D ∩ Iic a ⊆ D ∩ Iic b := inter_subset_inter_right _ (Iic_subset_Iic.mpr hab)
  have e : (D ∩ Iic b) \ (D ∩ Iic a) = D ∩ Ioc a b := by
    ext t
    simp only [Set.mem_sdiff, mem_inter_iff, mem_Iic, mem_Ioc]; grind
  rw [← e,measureReal_sdiff hsub (hd.isClosed.measurableSet.inter measurableSet_Iic)
    (measure_ne_top_of_subset inter_subset_left hd.measure_ne_top)]
  rfl

lemma mass_lip {D : Set ℝ} (hd : IsCompact D) (x y : Plane) :
    dist (mass D (x 0)) (mass D (y 0)) ≤ dist x y := by
  suffices hh : ∀ a b : ℝ, a ≤ b → dist (mass D a) (mass D b) ≤ dist a b by
    refine le_trans ?_ (PiLp.dist_apply_le x y 0)
    rcases le_total (x 0) (y 0) with h|h
    · exact hh _ _ h
    · simpa only [dist_comm (mass D (y 0)),dist_comm (y 0)] using hh _ _ h
  intro a b h
  rw [Real.dist_eq,Real.dist_eq,abs_sub_comm (mass D a),abs_sub_comm a,mass_diff hd h,
    abs_of_nonneg measureReal_nonneg, abs_of_nonneg (sub_nonneg.mpr h)]
  rw [← Real.volume_real_Ioc_of_le h]
  exact measureReal_mono inter_subset_right (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

lemma no_mix {D : Set ℝ} (hd : IsCompact D) (hn : D.Nonempty) {C : Set Plane}
    (hC : IsConnected C) (hsub : C ⊆ curve D) (hdiam : diam C < 1/2)
    {x y : Plane} (hx : x ∈ C) (hy : y ∈ C) (hin : x 0 ∈ D) (hout : y 0 ∉ D) : False := by
  let f (z : Plane) := infDist (z 0) D
  have hc : Continuous f := (continuous_infDist_pt D).comp (PiLp.continuous_apply _ _ _)
  have hz : 0 ∈ f '' C := ⟨x,hx,infDist_zero_of_mem hin⟩
  have hr : 0 < f y := (hd.isClosed.notMem_iff_infDist_pos hn).mp hout
  have hI := (hC.image f hc.continuousOn).Icc_subset hz (mem_image_of_mem f hy)
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / f y)
  have hb := (div_lt_iff₀ hr).mp hk
  let m : ℝ := 2*((k:ℝ)+1)
  have hm : 0 < m := by dsimp [m]; positivity
  have hm' : 0 < m+1 := by positivity
  have ha : 1/m ∈ Icc 0 (f y) := ⟨by positivity, (div_le_iff₀ hm).mpr (by dsimp [m]; nlinarith)⟩
  have hb' : 1/(m+1) ∈ Icc 0 (f y) := ⟨by positivity, (div_le_iff₀ hm').mpr (by dsimp [m]; nlinarith)⟩
  obtain ⟨u,hu,heu⟩ := hI ha
  obtain ⟨v,hv,hev⟩ := hI hb'
  have at_level (z : Plane) (hz : z ∈ C) (hz' : 0 < f z) :
      z 1 = Real.cos (Real.pi / f z) :=
    (hsub hz).2.2.resolve_left ((hd.isClosed.notMem_iff_infDist_pos hn).mpr hz')
  have h1 := at_level u hu (by rw [heu]; positivity)
  have h2 := at_level v hv (by rw [hev]; positivity)
  rw [heu, show Real.pi / (1/m) = (k+1:ℕ) * (2*Real.pi) by dsimp [m]; push_cast; field_simp,
    Real.cos_nat_mul_two_pi] at h1
  rw [hev, show Real.pi / (1/(m+1)) = (k+1:ℕ) * (2*Real.pi) + Real.pi by
    dsimp [m]; push_cast; field_simp, Real.cos_nat_mul_two_pi_add_pi] at h2
  have hbnd := ((compact_curve hd hn).isBounded.subset hsub)
  have hdist := (PiLp.dist_apply_le u v 1).trans ((dist_le_diam_of_mem hbnd hu hv).trans_lt hdiam).le
  rw [h1,h2,Real.dist_eq] at hdist
  norm_num at hdist

lemma mass_constant {D : Set ℝ} (hd : IsCompact D) (hn : D.Nonempty)
    (hirr : ∀ t ∈ D, Irrational t) {C : Set Plane} (hC : IsConnected C)
    (hc : C ⊆ curve D) (hs : diam C < 1/2) {x y : Plane} (hx : x ∈ C) (hy : y ∈ C) :
    mass D (x 0) = mass D (y 0) := by
  let p (z : Plane) := z 0
  have hp : IsConnected (p '' C) := hC.image _ (PiLp.continuous_apply _ _ _).continuousOn
  suffices H : ∀ x ∈ C, ∀ y ∈ C, p x ≤ p y → mass D (p x) = mass D (p y) by
    rcases le_total (p x) (p y) with h|h
    · exact H _ hx _ hy h
    · exact (H _ hy _ hx h).symm
  intro u hu v hv huv
  have hi := hp.Icc_subset (mem_image_of_mem p hu) (mem_image_of_mem p hv)
  by_cases he : p u ∈ D
  · have eq : p u = p v := by
      by_contra hne
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_of_le_of_ne huv hne)
      obtain ⟨z,hz,ez⟩ := hi ⟨hq.le,hq'.le⟩
      have hz' : p z ∈ D := by
        by_contra hnz
        exact no_mix hd hn hC hc hs hu hz he hnz
      exact hirr _ hz' ⟨q,ez.symm⟩
    rw [eq]
  · have ee : D ∩ Ioc (p u) (p v) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro t ⟨ht,ha,hb⟩
      obtain ⟨z,hz,ez⟩ := hi ⟨ha.le,hb⟩
      exact no_mix hd hn hC hc hs hz hu (show p z ∈ D by rw [ez]; exact ht) he
    have hh := mass_diff hd huv
    rw [ee,measureReal_empty] at hh
    linarith

end OscillatingPlane

open OscillatingPlane OMA.S_mo_308309 Set Metric MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_308309.main := by
  classical
  intro all
  obtain ⟨D,hd,hI,hi,hsize⟩ := fat
  have hn : D.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,measureReal_empty] at hsize
    norm_num at hsize
  have hcomp := compact_curve hd hn
  let x := pt 0 (wave D 0)
  let y := pt 1 (wave D 1)
  obtain ⟨n,C,hC,hx,hy,hgap⟩ := all 2 (curve D) (connected_curve hcomp) hcomp x
    (on_curve D ⟨le_rfl,zero_le_one⟩) y (on_curve D ⟨zero_le_one,le_rfl⟩) (1/2) (by norm_num)
  let v (i : ℕ) := if h : i ≤ n then (hC i h).2.1.nonempty.choose else x
  have hv (i : ℕ) (h : i ≤ n) : v i ∈ C i := by
    simp only [v,dif_pos h]
    exact (hC i h).2.1.nonempty.choose_spec
  let q (z : Plane) := mass D (z 0)
  have constancy (i : ℕ) (h : i ≤ n) {z : Plane} (hz : z ∈ C i) : q (v i) = q z :=
    mass_constant hd hn hi (hC i h).2.1 (hC i h).1 (hC i h).2.2 (hv i h) hz
  have bound (i : ℕ) (hit : i < n) :
      dist (q (v i)) (q (v (i+1))) ≤ gap (C i) (C (i+1)) := by
    apply le_csInf
    · exact ⟨dist (v i) (v (i+1)),v i,hv i hit.le,v (i+1),hv _ hit,rfl⟩
    · rintro _ ⟨u,hu,w,hw,rfl⟩
      rw [constancy i hit.le hu,constancy (i+1) hit hw]
      exact mass_lip hd u w
  have walk (k : ℕ) (hk : k ≤ n) :
      dist (q (v 0)) (q (v k)) ≤ ∑ i ∈ Finset.range k, gap (C i) (C (i+1)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      exact (dist_triangle _ (q (v k)) _).trans (add_le_add (ih (by omega)) (bound k hk))
  have e := (walk n le_rfl).trans_lt hgap
  rw [constancy 0 (Nat.zero_le _) hx,constancy n le_rfl hy] at e
  have h0 : D ∩ Iic (0:ℝ) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro t ⟨ht,hlt⟩
    exact not_le_of_gt (hI ht).1 hlt
  have h1 : D ∩ Iic (1:ℝ) = D := inter_eq_left.mpr (fun t ht => (hI ht).2.le)
  change dist (mass D 0) (mass D 1) < 1/2 at e
  rw [mass,mass,h0,h1,measureReal_empty,Real.dist_eq,zero_sub,abs_neg,
    abs_of_nonneg measureReal_nonneg] at e
  linarith
