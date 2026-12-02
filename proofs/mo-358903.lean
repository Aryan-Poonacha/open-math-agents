import OMAStatements.S_mo_358903

open Set Filter Metric Real
open scoped Topology ContinuousMap
namespace OMA.S_mo_358903

abbrev Band := Set.Ioo (0 : ℝ) 1
abbrev S2 := sphereModel 2
abbrev S0 := sphereModel 0

noncomputable def radius (x : ℝ) := Real.sqrt (1-x^2)
noncomputable def detAt (θ y z : ℝ) := z*Real.cos θ - y*Real.sin θ

theorem rad_pos {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) : 0 < radius x :=
  Real.sqrt_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 1+x by linarith [hx.1])])

theorem rad_sq {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) : (radius x)^2 = 1-x^2 :=
  Real.sq_sqrt ((Real.sqrt_pos.mp (rad_pos hx)).le)

theorem sphere_sq (p : S2) : (p.val 0)^2 + (p.val 1)^2 + (p.val 2)^2 = 1 := by
  have h := congrArg (fun a : ℝ => a^2) (mem_sphere_zero_iff_norm.mp p.property)
  rw [EuclideanSpace.real_norm_sq_eq] at h
  simpa [Fin.sum_univ_succ, add_assoc] using h

def mkThree (x y z : ℝ) (h : x^2+y^2+z^2=1) : S2 :=
  ⟨WithLp.toLp 2 ![x,y,z], mem_sphere_zero_iff_norm.mpr (by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, add_assoc] using h)⟩

theorem sign_sq (p : S0) : (p.val 0)^2 = 1 := by
  have h := congrArg (fun x : ℝ => x^2) (mem_sphere_zero_iff_norm.mp p.property)
  rw [EuclideanSpace.real_norm_sq_eq] at h
  simpa [Fin.sum_univ_succ] using h

def mkSign (s : ℝ) (hs : s^2 = 1) : S0 :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 => s), mem_sphere_zero_iff_norm.mpr (by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] using hs)⟩

def walls : Set S2 := {p | p.val 0 ∈ Set.Ioo (0:ℝ) 1 ∧
  detAt ((p.val 0)⁻¹) (p.val 1) (p.val 2) = 0}

noncomputable def parametr (p : S0 × Band) : walls := by
  let x : ℝ := p.2.val
  let d := (p.1.val 0)*radius x
  let c := Real.cos x⁻¹
  let s := Real.sin x⁻¹
  have hcs : c^2+s^2=1 := Real.cos_sq_add_sin_sq _
  have hd : d^2=1-x^2 := by rw [show d = _ * _ by rfl, mul_pow, sign_sq, one_mul, rad_sq p.2.property]
  have hsum : (d*c)^2+(d*s)^2=d^2 := by linear_combination d^2*hcs
  refine ⟨mkThree x (d*c) (d*s) (by linarith),p.2.property,?_⟩
  change d*s*c - d*c*s = 0
  ring

noncomputable def coeff (p : walls) : ℝ :=
  ((p.val.val 1)*Real.cos (p.val.val 0)⁻¹ + (p.val.val 2)*Real.sin (p.val.val 0)⁻¹) / radius (p.val.val 0)

theorem coeff_coords (p : walls) :
    coeff p * radius (p.val.val 0) * Real.cos (p.val.val 0)⁻¹ = p.val.val 1 ∧
    coeff p * radius (p.val.val 0) * Real.sin (p.val.val 0)⁻¹ = p.val.val 2 ∧
    (coeff p)^2 = 1 := by
  let x := p.val.val 0
  let y := p.val.val 1
  let z := p.val.val 2
  let c := Real.cos x⁻¹
  let s := Real.sin x⁻¹
  have ht : z*c-y*s = 0 := p.property.2
  have hcs : c^2+s^2=1 := Real.cos_sq_add_sin_sq _
  have hn : x^2+y^2+z^2=1 := sphere_sq p.val
  have hr : (radius x)^2=1-x^2 := rad_sq p.property.1
  have hrp : radius x ≠ 0 := (rad_pos p.property.1).ne'
  have hcoeff : coeff p * radius x = y*c+z*s := div_mul_cancel₀ _ hrp
  have h1 : (y*c+z*s)*c=y := by linear_combination y*hcs+s*ht
  have h2 : (y*c+z*s)*s=z := by linear_combination z*hcs-c*ht
  refine ⟨hcoeff ▸ h1,hcoeff ▸ h2,?_⟩
  change ((y*c+z*s)/radius x)^2=1
  rw [div_pow, div_eq_iff (pow_ne_zero _ hrp), one_mul]
  nlinarith [show (y*c+z*s)^2 = y^2+z^2 by linear_combination y*h1 + z*h2]

noncomputable def recover (p : walls) : S0 × Band :=
  (mkSign (coeff p) (coeff_coords p).2.2, ⟨_,p.property.1⟩)

theorem continuous_param : Continuous parametr := by
  have hx : Continuous (fun p : S0 × Band => p.2.val) := by fun_prop
  have hv := hx.inv₀ (fun p => p.2.property.1.ne')
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [radius] <;> fun_prop (disch := intro p; exact p.2.property.1.ne')

theorem continuous_recover : Continuous recover := by
  have hx : Continuous (fun p : walls => p.val.val 0) := by fun_prop
  have hc : Continuous coeff := by
    unfold coeff radius
    fun_prop (disch := first | exact fun p => p.property.1.1.ne' | exact fun p => (rad_pos p.property.1).ne')
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => hc)
  · exact hx.subtype_mk _

noncomputable def wallsHomeo : walls ≃ₜ S0 × Band where
  toFun := recover
  invFun := parametr
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · exact (coeff_coords p).1
    · exact (coeff_coords p).2.1
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      ext i
      fin_cases i
      change ((p.1.val 0 * radius p.2.val * Real.cos p.2.val⁻¹)*Real.cos p.2.val⁻¹ +
        (p.1.val 0 * radius p.2.val * Real.sin p.2.val⁻¹)*Real.sin p.2.val⁻¹)/radius p.2.val = p.1.val 0
      rw [div_eq_iff (rad_pos p.2.property).ne']
      linear_combination p.1.val 0 * radius p.2.val * Real.cos_sq_add_sin_sq p.2.val⁻¹
    · rfl
  continuous_toFun := continuous_recover
  continuous_invFun := continuous_param

theorem walls_type : Nonempty (walls ≃ₕ S0) := by
  let : ContractibleSpace Band := (convex_Ioo (0:ℝ) 1).contractibleSpace ⟨1/2,by constructor <;> norm_num⟩
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit Band
  exact ⟨(wallsHomeo.toHomotopyEquiv.trans ((ContinuousMap.HomotopyEquiv.refl S0).prodCongr e)).trans
    (Homeomorph.prodUnique S0 Unit).toHomotopyEquiv⟩


theorem no_cross (x y z : ℝ → ℝ) (cx : Continuous x) (cy : Continuous y) (cz : Continuous z)
    (x0 : x 0 = 0) (x1 : x 1 = 1)
    (hn : ∀ t, (x t)^2+(y t)^2+(z t)^2=1)
    (avoid : ∀ t, x t ∈ Set.Ioo (0:ℝ) 1 → detAt (x t)⁻¹ (y t) (z t) ≠ 0) : False := by
  let Z := Set.Icc (0:ℝ) 1 ∩ {t | x t = 0}
  have comp : IsCompact Z := isCompact_Icc.inter_right (isClosed_eq cx continuous_const)
  obtain ⟨u,hu,hmax⟩ := comp.exists_isMaxOn (show Z.Nonempty from ⟨0,by simp [Z,x0]⟩)
    (f := id) continuous_id.continuousOn
  have hu0 : 0 ≤ u := hu.1.1
  have hxu : x u = 0 := hu.2
  have hu1 : u < 1 := lt_of_le_of_ne hu.1.2 (fun h => by rw [h,x1] at hxu; norm_num at hxu)
  have pos (t : ℝ) (ht : t ∈ Set.Ioc u 1) : 0 < x t := by
    by_contra! htneg
    obtain ⟨v,hv,hv0⟩ := intermediate_value_Icc ht.2 cx.continuousOn
      (show (0:ℝ) ∈ Set.Icc (x t) (x 1) from ⟨htneg,by rw [x1]; norm_num⟩)
    have hvZ : v ∈ Z := ⟨⟨(hu0.trans ht.1.le).trans hv.1,hv.2⟩,hv0⟩
    exact (not_le_of_gt (ht.1.trans_le hv.1)) (hmax hvZ)
  obtain ⟨θ,hθ⟩ : ∃ θ, detAt θ (y u) (z u) ≠ 0 := by
    by_cases hz : z u = 0
    · refine ⟨Real.pi/2,?_⟩
      simp [detAt,hz]
      have hs := hn u
      rw [hxu,hz] at hs
      intro h
      rw [h] at hs
      norm_num at hs
    · exact ⟨0,by simpa [detAt] using hz⟩
  let d := detAt θ (y u) (z u)
  let H := {t : ℝ | x t < 1 ∧ 0 < detAt θ (y t) (z t) * d}
  have op : IsOpen H := (isOpen_lt cx continuous_const).inter
    (isOpen_lt continuous_const (show Continuous (fun t => detAt θ (y t) (z t)*d) by
      unfold detAt; fun_prop))
  have memH : u ∈ H := ⟨by linarith,by change 0 < d*d; exact mul_self_pos.mpr hθ⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds memH)
  let b := min (u+ε/2) 1
  have ub : u < b := lt_min (by linarith) hu1
  have b1 : b ≤ 1 := min_le_right _ _
  have hbH {t : ℝ} (ht : t ∈ Set.Ioc u b) : t ∈ H := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
    have := min_le_left (u+ε/2) (1:ℝ)
    have hb' : t ≤ min (u+ε/2) 1 := ht.2
    linarith
  have hpos {t : ℝ} (ht : t ∈ Set.Ioc u b) : 0 < x t := pos t ⟨ht.1,ht.2.trans b1⟩
  have attain (α : ℝ) : ∃ t ∈ Set.Ioc u b, Real.cos (x t)⁻¹ = Real.cos α ∧
      Real.sin (x t)⁻¹ = Real.sin α := by
    have hxb := hpos (show b ∈ Set.Ioc u b from ⟨ub,le_rfl⟩)
    obtain ⟨m,hm⟩ := exists_nat_gt (((x b)⁻¹-α)/(2*Real.pi))
    rw [div_lt_iff₀ (by positivity)] at hm
    have hlarge : (x b)⁻¹ < α + (m:ℝ)*(2*Real.pi) := by linarith
    have hsmall := inv_lt_of_inv_lt₀ hxb hlarge
    have hpositive : 0 < (α + (m:ℝ)*(2*Real.pi))⁻¹ := inv_pos.mpr ((inv_pos.mpr hxb).trans hlarge)
    obtain ⟨t,ht,hxt⟩ := intermediate_value_Icc ub.le cx.continuousOn
      (show (α+(m:ℝ)*(2*Real.pi))⁻¹ ∈ Set.Icc (x u) (x b) from ⟨hxu ▸ hpositive.le,hsmall.le⟩)
    have htu : u ≠ t := by rintro rfl; linarith
    refine ⟨t,⟨lt_of_le_of_ne ht.1 htu,ht.2⟩,?_,?_⟩ <;> rw [hxt,inv_inv]
    · exact Real.cos_add_nat_mul_two_pi _ _
    · exact Real.sin_add_nat_mul_two_pi _ _
  obtain ⟨t,ht,htc,hts⟩ := attain θ
  obtain ⟨v,hv,hvc,hvs⟩ := attain (θ+Real.pi)
  let g (a : ℝ) := detAt (x a)⁻¹ (y a) (z a)*d
  have hcont : ContinuousOn g (Set.Ioc u b) := by
    have hi := cx.continuousOn.inv₀ (fun t ht => (hpos ht).ne')
    exact ((cz.continuousOn.mul (Real.continuous_cos.comp_continuousOn hi)).sub (cy.continuousOn.mul (Real.continuous_sin.comp_continuousOn hi))).mul continuousOn_const
  have gt : 0 < g t := by simpa [g,detAt,htc,hts] using (hbH ht).2
  have gv : g v < 0 := by
    have hh := (hbH hv).2
    change 0 < (z v*cos θ-y v*sin θ)*d at hh
    simp only [g,detAt,hvc,hvs,Real.cos_add_pi,Real.sin_add_pi]
    nlinarith
  obtain ⟨p,hp,hpg⟩ := isPreconnected_Ioc.intermediate_value hv ht hcont
    (show (0:ℝ) ∈ Set.Icc (g v) (g t) from ⟨gv.le,gt.le⟩)
  exact (mul_ne_zero (avoid p ⟨hpos hp,(hbH hp).1⟩) hθ) hpg

end OMA.S_mo_358903

open OMA.S_mo_358903 in
theorem OMA.solution : type_of% @OMA.S_mo_358903.main := by
  intro claim
  have h := claim 2 0 walls walls_type 0
  have hsub : Subsingleton (ZerothHomotopy (↥(wallsᶜ))) := by simpa [predicted] using h
  let p : ↥(wallsᶜ) := ⟨mkThree 0 1 0 (by norm_num),fun h => (lt_irrefl 0) h.1.1⟩
  let q : ↥(wallsᶜ) := ⟨mkThree 1 0 0 (by norm_num),fun h => (lt_irrefl 1) h.1.2⟩
  have eq := hsub.elim (ZerothHomotopy.mk p) (ZerothHomotopy.mk q)
  obtain ⟨γ⟩ : Joined p q := Quotient.exact eq
  let f (i : Fin 3) (t : ℝ) : ℝ := (γ.extend t).val.val i
  have cf (i : Fin 3) : Continuous (f i) := by unfold f; fun_prop
  apply no_cross (f 0) (f 1) (f 2) (cf _) (cf _) (cf _)
  · dsimp only [f]; rw [γ.extend_zero]; rfl
  · dsimp only [f]; rw [γ.extend_one]; rfl
  · exact fun t => sphere_sq (γ.extend t).val
  · exact fun t hx hz => (γ.extend t).property ⟨hx,hz⟩

