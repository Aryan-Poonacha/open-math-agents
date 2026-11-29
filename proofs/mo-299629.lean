import OMAStatements.S_mo_299629

open CategoryTheory

def der299629c (n : ℤ) : ZMod 4 := if 0 ≤ n then 2 else if Even n then 1 else 0

theorem der299629c_mul (n : ℤ) : der299629c (n + 1) * der299629c n = 0 := by
  unfold der299629c
  by_cases h : 0 ≤ n
  · rw [if_pos (show 0 ≤ n + 1 by omega), if_pos h]
    decide
  · rw [if_neg h]
    by_cases h2 : 0 ≤ n + 1
    · have hn : n = -1 := by omega
      subst hn
      rw [if_pos h2]
      decide
    · rw [if_neg h2]
      rcases Int.even_or_odd n with he | ho
      · rw [if_pos he, if_neg (Int.not_even_iff_odd.mpr he.add_one)]
        simp
      · rw [if_neg (Int.not_even_iff_odd.mpr ho), if_pos ho.add_one]
        simp

noncomputable def der299629F : CochainComplex (ModuleCat.{0} (ZMod 4)) ℤ :=
  CochainComplex.of (fun _ => ModuleCat.of (ZMod 4) (ZMod 4))
    (fun n => ModuleCat.ofHom (der299629c n • LinearMap.id))
    (fun n => by
      ext x
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
        ModuleCat.hom_zero, LinearMap.zero_apply]
      rw [← mul_assoc, der299629c_mul, zero_mul])

theorem der299629F_d (n : ℤ) (x : ZMod 4) :
    (der299629F.d n (n + 1)).hom x = der299629c n * x := by
  simp [der299629F, CochainComplex.of_d]
  rfl

theorem der299629c_exact (m : ℤ) (hm : m + 1 ≠ 0) :
    ∀ x : ZMod 4, der299629c (m + 1) * x = 0 → ∃ y : ZMod 4, der299629c m * y = x := by
  unfold der299629c
  by_cases h0 : 0 ≤ m
  · rw [if_pos (by omega : (0 : ℤ) ≤ m + 1), if_pos h0]
    decide
  · have hm1 : ¬ 0 ≤ m + 1 := by omega
    rw [if_neg hm1, if_neg h0]
    rcases Int.even_or_odd m with he | ho
    · rw [if_neg (Int.not_even_iff_odd.mpr he.add_one), if_pos he]
      intro x _
      exact ⟨x, one_mul _⟩
    · rw [if_pos ho.add_one, if_neg (Int.not_even_iff_odd.mpr ho)]
      intro x hx
      rw [one_mul] at hx
      exact ⟨0, by rw [hx, zero_mul]⟩

theorem der299629F_exact (n : ℤ) (hn : n ≠ 0) : der299629F.ExactAt n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  rw [HomologicalComplex.exactAt_iff' der299629F m (m + 1) (m + 1 + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨y, hy⟩ := der299629c_exact m hn x ((der299629F_d (m + 1) x).symm.trans hx)
  exact ⟨y, (der299629F_d m y).trans hy⟩

noncomputable def der299629M : ModuleCat.{0} (ZMod 4) :=
  ModuleCat.of (ZMod 4) (ZMod 4 ⧸ Submodule.span (ZMod 4) {(2 : ZMod 4)})

theorem der299629_two_le : Submodule.span (ZMod 4) {(2 : ZMod 4)} ≤
    LinearMap.ker ((2 : ZMod 4) • LinearMap.id) := by
  rw [Submodule.span_le, Set.singleton_subset_iff]
  show (2 : ZMod 4) • (2 : ZMod 4) = 0
  decide

noncomputable def der299629φ : der299629M ⟶ der299629F.X 0 :=
  ModuleCat.ofHom ((Submodule.span (ZMod 4) {(2 : ZMod 4)}).liftQ
    ((2 : ZMod 4) • LinearMap.id) der299629_two_le)

theorem der299629φ_mk (z : ZMod 4) :
    der299629φ.hom (Submodule.Quotient.mk z) = 2 * z := rfl

theorem der299629φ_d : der299629φ ≫ der299629F.d 0 (0 + 1) = 0 := by
  ext x
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  show (der299629F.d 0 (0 + 1)).hom (der299629φ.hom (Submodule.Quotient.mk z)) = 0
  rw [der299629φ_mk]
  refine (der299629F_d 0 (2 * z)).trans ?_
  unfold der299629c
  rw [if_pos le_rfl, ← mul_assoc, show (2 : ZMod 4) * 2 = 0 by decide, zero_mul]
  rfl

noncomputable def der299629ι :
    (HomologicalComplex.single (ModuleCat.{0} (ZMod 4)) (ComplexShape.up ℤ) 0).obj der299629M ⟶
      der299629F :=
  HomologicalComplex.mkHomFromSingle der299629φ (fun k hk => by
    obtain rfl : k = 0 + 1 := hk.symm
    exact der299629φ_d)

theorem der299629M_ne : ¬ Subsingleton der299629M := by
  intro h
  have h1 : (Submodule.Quotient.mk (1 : ZMod 4) : ZMod 4 ⧸ Submodule.span (ZMod 4) {(2 : ZMod 4)}) = 0 :=
    @Subsingleton.elim _ h _ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h1
  revert h1
  decide

theorem der299629M_two (m : ZMod 4 ⧸ Submodule.span (ZMod 4) {(2 : ZMod 4)}) :
    (2 : ZMod 4) • m = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
  exact ⟨z, by rw [smul_eq_mul, smul_eq_mul, mul_comm]⟩

theorem der299629ι_f : der299629ι.f 0 =
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 der299629M).hom ≫ der299629φ :=
  HomologicalComplex.mkHomFromSingle_f _ _

theorem der299629φ_inj : Function.Injective der299629φ.hom := by
  intro x y hxy
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [der299629φ_mk, der299629φ_mk] at hxy
  show (Submodule.Quotient.mk z : ZMod 4 ⧸ Submodule.span (ZMod 4) {(2 : ZMod 4)}) =
    Submodule.Quotient.mk w
  rw [Submodule.Quotient.eq, Submodule.mem_span_singleton]
  have key : ∀ z w : ZMod 4, 2 * z = 2 * w → ∃ a : ZMod 4, a * 2 = z - w := by decide
  obtain ⟨a, ha⟩ := key z w hxy
  exact ⟨a, by rw [smul_eq_mul]; exact ha⟩

theorem der299629F_d_to0 (i : ℤ) : der299629F.d i 0 = 0 := by
  by_cases h : i + 1 = 0
  · obtain rfl : i = -1 := by omega
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    show (der299629F.d (-1) (-1 + 1)).hom x = 0
    refine (der299629F_d (-1) x).trans ?_
    unfold der299629c
    rw [if_neg (by omega), if_neg (by decide)]
    exact zero_mul (M₀ := ZMod 4) _
  · exact der299629F.shape i 0 (by simp; omega)

theorem der299629ι_qi : QuasiIso der299629ι := by
  rw [quasiIso_iff]
  intro i
  by_cases hi : i = 0
  · subst hi
    rw [quasiIsoAt_iff, ShortComplex.quasiIso_iff_of_zeros _
      ((HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 der299629M _
        (by simp)).eq_of_src _ _)
      ((HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 der299629M _
        (by simp)).eq_of_tgt _ _)
      (der299629F_d_to0 _)]
    constructor
    · rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      have key : ∀ (j : ℤ) (_ : j = 0 + 1) (y : ZMod 4), (der299629F.d 0 j).hom y = 2 * y := by
        rintro j rfl y
        refine (der299629F_d 0 y).trans ?_
        rfl
      have h2 : (2 : ZMod 4) * (show ZMod 4 from x) = 0 :=
        (key _ (CochainComplex.next ℤ 0) x).symm.trans hx
      have key2 : ∀ x : ZMod 4, 2 * x = 0 → ∃ z : ZMod 4, 2 * z = x := by decide
      obtain ⟨z, hz⟩ := key2 _ h2
      let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 der299629M
      refine ⟨e.inv.hom (show der299629M from Submodule.Quotient.mk z), ?_⟩
      show (der299629ι.f 0).hom _ = x
      have he : ∀ m : der299629M, e.hom.hom (e.inv.hom m) = m := fun m => by
        have := congrArg (fun φ' => ModuleCat.Hom.hom φ' m) e.inv_hom_id
        simpa using this
      rw [der299629ι_f]
      exact (congrArg der299629φ.hom (he (show der299629M from Submodule.Quotient.mk z))).trans
        ((der299629φ_mk z).trans hz)
    · show Mono (der299629ι.f 0)
      rw [der299629ι_f, ModuleCat.mono_iff_injective]
      simp only [ModuleCat.hom_comp, LinearMap.coe_comp]
      refine der299629φ_inj.comp ?_
      exact (ModuleCat.mono_iff_injective _).mp inferInstance
  · exact (quasiIsoAt_iff_exactAt _ _ (HomologicalComplex.exactAt_single_obj
      (c := ComplexShape.up ℤ) (j := 0) der299629M i hi)).mpr (der299629F_exact i hi)

theorem OMA.solution : type_of% @OMA.S_mo_299629.main := by
  intro h
  letI := HasDerivedCategory.standard (ModuleCat.{0} (ZMod 4))
  have hqi := der299629ι_qi
  have hiso : IsIso (DerivedCategory.Q.map der299629ι) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := der299629ι)).mpr hqi
  obtain ⟨f, hf⟩ := h (ZMod 4) der299629M der299629F (fun n => Module.Free.self (ZMod 4))
    ⟨(asIso (DerivedCategory.Q.map der299629ι)).symm⟩
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 der299629M
  have htwo : ∀ t : ((HomologicalComplex.single (ModuleCat.{0} (ZMod 4)) (ComplexShape.up ℤ)
      0).obj der299629M).X 0, (2 : ZMod 4) • t = 0 := by
    intro t
    have h1' : ∀ t, e.inv.hom (e.hom.hom t) = t := fun t => by
      have := congrArg (fun φ' => ModuleCat.Hom.hom φ' t) e.hom_inv_id
      simpa using this
    rw [← h1' t, ← map_smul,
      show (2 : ZMod 4) • e.hom.hom t = 0 from der299629M_two _, map_zero]
  have hzero : der299629ι ≫ f = 0 := by
    apply HomologicalComplex.from_single_hom_ext
    rw [HomologicalComplex.comp_f, der299629ι_f, HomologicalComplex.zero_f]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective (Submodule.span (ZMod 4) {(2 : ZMod 4)})
      (e.hom.hom m)
    show (f.f 0).hom (der299629φ.hom (e.hom.hom m)) = 0
    rw [← hz, der299629φ_mk]
    exact ((f.f 0).hom.map_smul (2 : ZMod 4) (show ↑(der299629F.X 0) from z)).trans (htwo _)
  have hq : QuasiIso (der299629ι ≫ f) := inferInstance
  rw [hzero] at hq
  have h0 := (quasiIso_iff _).mp hq 0
  rw [quasiIsoAt_iff_isIso_homologyMap, HomologicalComplex.homologyMap_zero] at h0
  have hz : Limits.IsZero (((HomologicalComplex.single (ModuleCat.{0} (ZMod 4))
      (ComplexShape.up ℤ) 0).obj der299629M).homology 0) :=
    Limits.IsZero.of_mono_zero _ (((HomologicalComplex.single (ModuleCat.{0} (ZMod 4))
      (ComplexShape.up ℤ) 0).obj der299629M).homology 0)
  have hM : Limits.IsZero der299629M :=
    hz.of_iso (HomologicalComplex.singleObjHomologySelfIso _ _ _).symm
  exact der299629M_ne ((ModuleCat.isZero_iff_subsingleton).mp hM)
