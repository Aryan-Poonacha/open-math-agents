import OMAStatements.S_mo_490949

open OMA.S_mo_490949 Set Function

namespace OMA.Mo490949

def cornerZ : Fin 5 → ℤ × ℤ := ![(0,0), (6,0), (7,1), (3,6), (0,4)]
def v (i : Fin 5) : Point := ((cornerZ i).1, (cornerZ i).2)
def win3 : Fin 3 → Fin 5 := ![0, 2, 3]
def win4 : Fin 4 → Fin 5 := ![0, 2, 3, 4]

def areaZ {n : ℕ} (f : Fin n → Fin 5) : ℤ :=
  ∑ i, ((cornerZ (f i)).1 * (cornerZ (f (following i))).2 -
    (cornerZ (f i)).2 * (cornerZ (f (following i))).1)

def certificate {n : ℕ} (f w : Fin n → Fin 5) : Prop :=
  areaZ f ≤ areaZ w ∧ (areaZ f = areaZ w →
    Injective f ∧ ∀ j, (∃ i, f i = j) ↔ (∃ i, w i = j))

theorem cert3 : ∀ f : Fin 3 → Fin 5, certificate f win3 := by
  have check : ∀ a b c : Fin 5, certificate ![a,b,c] win3 := by
    unfold certificate Function.Injective
    decide
  intro f
  have eq : ![f 0,f 1,f 2] = f := by funext i; fin_cases i <;> rfl
  exact eq ▸ check (f 0) (f 1) (f 2)

set_option maxHeartbeats 1000000 in
theorem cert4 : ∀ f : Fin 4 → Fin 5, certificate f win4 := by
  have check : ∀ a b c d : Fin 5, certificate ![a,b,c,d] win4 := by
    unfold certificate Function.Injective
    decide
  intro f
  have eq : ![f 0,f 1,f 2,f 3] = f := by funext i; fin_cases i <;> rfl
  exact eq ▸ check (f 0) (f 1) (f 2) (f 3)

theorem area_cast {n : ℕ} (f : Fin n → Fin 5) : (areaZ f : ℝ) = twiceArea (v ∘ f) := by
  simp [areaZ, twiceArea, v, Function.comp_def]

theorem v_inj : Injective v := by
  have hz : Injective cornerZ := by unfold Function.Injective; decide
  intro i j he
  apply hz
  apply Prod.ext
  · have h : ((cornerZ i).1 : ℝ) = (cornerZ j).1 := congrArg Prod.fst he
    exact_mod_cast h
  · have h : ((cornerZ i).2 : ℝ) = (cornerZ j).2 := congrArg Prod.snd he
    exact_mod_cast h

def Good {n : ℕ} (w p : Fin n → Point) : Prop :=
  twiceArea p ≤ twiceArea w ∧ (twiceArea p = twiceArea w →
    Injective p ∧ range p = range w)

theorem cornerGood {n : ℕ} {w f : Fin n → Fin 5} (h : certificate f w) :
    Good (v ∘ w) (v ∘ f) := by
  obtain ⟨hb,he⟩ := h
  refine ⟨by rw [← area_cast, ← area_cast]; exact_mod_cast hb, ?_⟩
  intro hv
  rw [← area_cast, ← area_cast] at hv
  obtain ⟨hin,hr⟩ := he (by exact_mod_cast hv)
  refine ⟨v_inj.comp hin, ?_⟩
  have hR : range f = range w := Set.ext (fun x => hr x)
  rw [range_comp, range_comp, hR]

theorem next_ne {n : ℕ} (hn : 1 < n) (j : Fin n) : following j ≠ j := by
  intro he
  have hv := congrArg Fin.val he
  change (j.val+1)%n = j.val at hv
  by_cases h : j.val+1 < n
  · rw [Nat.mod_eq_of_lt h] at hv
    omega
  · have h' : j.val+1 = n := by omega
    rw [h', Nat.mod_self] at hv
    omega

theorem interpolate {n : ℕ} (hn : 1 < n) (p : Fin n → Point) (i : Fin n)
    (x y : Point) (a b : ℝ) (hab : a+b=1) :
    twiceArea (update p i (a • x + b • y)) =
      a * twiceArea (update p i x) + b * twiceArea (update p i y) := by
  have eqb : b = 1-a := by linarith
  subst b
  simp only [twiceArea, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hne := next_ne hn j
  by_cases h : j = i <;> by_cases k : following j = i
  · exact (hne (k.trans h.symm)).elim
  all_goals simp [Function.update, h, k, next_ne hn i, Prod.smul_fst, Prod.smul_snd] <;> ring

theorem good_slice {n : ℕ} (hn : 1 < n) (w p : Fin n → Point) (i : Fin n) :
    Convex ℝ {x | Good w (update p i x)} := by
  apply convex_iff_forall_pos.mpr
  intro x hx y hy a b ha hb hab
  obtain ⟨hx,ex⟩ := hx
  obtain ⟨hy,ey⟩ := hy
  change Good w (update p i (a • x + b • y))
  constructor
  · rw [interpolate hn _ _ _ _ a b hab]
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hx), mul_nonneg hb.le (sub_nonneg.mpr hy),
      congrArg (fun t : ℝ => t * twiceArea w) hab]
  · intro he
    rw [interpolate hn _ _ _ _ a b hab] at he
    have balance : a * (twiceArea w - twiceArea (update p i x)) +
        b * (twiceArea w - twiceArea (update p i y)) = 0 := by
      nlinarith [congrArg (fun t : ℝ => t * twiceArea w) hab]
    have hxx : twiceArea (update p i x) = twiceArea w := by
      by_contra! h
      nlinarith [mul_pos ha (sub_pos.mpr (lt_of_le_of_ne hx h)),
        mul_nonneg hb.le (sub_nonneg.mpr hy)]
    have hyy : twiceArea (update p i y) = twiceArea w := by
      by_contra! h
      nlinarith [mul_pos hb (sub_pos.mpr (lt_of_le_of_ne hy h)),
        mul_nonneg ha.le (sub_nonneg.mpr hx)]
    obtain ⟨hi,hr⟩ := ex hxx
    have hh : x ∈ range (update p i y) := by
      rw [(ey hyy).2, ← hr]
      exact ⟨i, update_self i x p⟩
    obtain ⟨j,hj⟩ := hh
    have hxy : x = y := by
      by_cases hji : j = i
      · subst j
        simpa using hj.symm
      · have eq : update p i x j = update p i x i := by simpa [hji] using hj
        exact (hji (hi eq)).elim
    subst y
    simpa [← add_smul, hab] using And.intro hi hr

theorem hullGood {n : ℕ} (hn : 1 < n) (w : Fin n → Fin 5)
    (h : ∀ f, certificate f w) (p : Fin n → Point) (hp : ∀ i, p i ∈ convexHull ℝ (range v)) :
    Good (v ∘ w) p := by
  classical
  have aux (s : Finset (Fin n)) : ∀ q : Fin n → Point,
      (∀ i ∈ s, q i ∈ convexHull ℝ (range v)) →
      (∀ i ∉ s, q i ∈ range v) → Good (v ∘ w) q := by
    induction s using Finset.induction_on with
    | empty =>
      intro q _ hq
      choose f hf using fun i => hq i (Finset.notMem_empty i)
      have he : v ∘ f = q := funext hf
      exact he ▸ cornerGood (h f)
    | @insert i s hi ih =>
      intro q hq hr
      have hsub : range v ⊆ {x | Good (v ∘ w) (update q i x)} := by
        intro x hx
        apply ih
        · intro j hj
          have hji : j ≠ i := fun he => hi (he ▸ hj)
          simpa [hji] using hq j (Finset.mem_insert_of_mem hj)
        · intro j hj
          by_cases he : j = i
          · subst j; simpa using hx
          · simpa [he] using hr j (by simp [he,hj])
      have he := (convexHull_min hsub (good_slice hn (v ∘ w) q i)) (hq i (Finset.mem_insert_self ..))
      simpa using he
  exact aux Finset.univ p (fun i _ => hp i) (by simp)

noncomputable def region : Set Point := convexHull ℝ (range v)

theorem member (i : Fin 5) : v i ∈ region := subset_convexHull ℝ _ (mem_range_self i)

def normal : Fin 5 → ℤ × ℤ := ![(-1,-1), (1,-2), (1,0), (0,1), (-1,1)]

noncomputable def expose (i : Fin 5) : Point →ₗ[ℝ] ℝ :=
  ((normal i).1 : ℝ) • LinearMap.fst ℝ ℝ ℝ + ((normal i).2 : ℝ) • LinearMap.snd ℝ ℝ ℝ

theorem strict {i j : Fin 5} (h : j ≠ i) : expose i (v j) < expose i (v i) := by
  have check : ∀ i j : Fin 5, j ≠ i →
      (normal i).1 * (cornerZ j).1 + (normal i).2 * (cornerZ j).2 <
      (normal i).1 * (cornerZ i).1 + (normal i).2 * (cornerZ i).2 := by decide
  simpa [expose, v] using (show
      ((normal i).1 : ℝ) * (cornerZ j).1 + (normal i).2 * (cornerZ j).2 <
      ((normal i).1 : ℝ) * (cornerZ i).1 + (normal i).2 * (cornerZ i).2 by exact_mod_cast check i j h)

theorem actual_corner (i : Fin 5) : v i ∉ convexHull ℝ (range v \ {v i}) := by
  have h : range v \ {v i} ⊆ {p | expose i p < expose i (v i)} := by
    rintro _ ⟨⟨j,rfl⟩, hj⟩
    exact strict (fun he => hj (he ▸ rfl))
  exact fun hi => lt_irrefl (expose i (v i)) (convexHull_min h (convex_halfSpace_lt (expose i).isLinear _) hi)

theorem boundary (i : Fin 5) : v i ∈ frontier region := by
  have h : range v ⊆ {p | expose i p ≤ expose i (v i)} := by
    rintro _ ⟨j,rfl⟩
    by_cases he : j=i
    · simpa [he]
    · exact (strict he).le
  have upper := convexHull_min h (convex_halfSpace_le (expose i).isLinear _)
  refine ⟨subset_closure (member i), ?_⟩
  intro hint
  obtain ⟨j,hj⟩ := exists_ne i
  let f (t : ℝ) := v i + t • (v i - v j)
  have hc : Continuous f := by dsimp [f]; fun_prop
  have he : ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), f t ∈ region :=
    hc.continuousAt.continuousWithinAt.preimage_mem_nhdsWithin
      (by simpa [f] using mem_interior_iff_mem_nhds.mp hint)
  have hp : ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hmem⟩ := (hp.and he).exists
  have hu := upper hmem
  change expose i (v i + t • (v i - v j)) ≤ expose i (v i) at hu
  simp at hu
  exact (not_le_of_gt (mul_pos ht (sub_pos.mpr (strict hj)))) hu

theorem hasInterior : (interior region).Nonempty := by
  let S := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1
  have hop : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  have sub : S ⊆ region := by
    rintro ⟨x,y⟩ ⟨⟨hx,hx'⟩,hy,hy'⟩
    let w : Fin 3 → ℝ := ![1 - x/6 - y/4, x/6, y/4]
    let z : Fin 3 → Point := ![v 0, v 1, v 4]
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _
      fin_cases i <;> simp [w, Matrix.cons_val] <;> linarith
    have hs : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_succ]
    have hm : ∀ i ∈ (Finset.univ : Finset (Fin 3)), z i ∈ region := by
      intro i _
      fin_cases i <;> apply member
    have hv := (convex_convexHull ℝ (range v)).sum_mem hw hs hm
    have eq : ∑ i, w i • z i = (x,y) := by
      have vb : v 1 = (6,0) := by norm_num [v, cornerZ]
      have ve : v 4 = (0,4) := by change (((0:ℤ):ℝ), ((4:ℤ):ℝ)) = _; norm_num
      have va : v 0 = (0,0) := by norm_num [v, cornerZ]
      apply Prod.ext <;> norm_num [Fin.sum_univ_succ, w, z, va, vb, ve] <;> ring
    exact eq ▸ hv
  refine ⟨(1/2,1/2), (interior_maximal sub hop) ?_⟩
  norm_num [S]

def edgesZ {n : ℕ} (f : Fin n → Fin 5) : Prop :=
  ∀ i j, 0 ≤ ((cornerZ (f (following i))).1 - (cornerZ (f i)).1) *
      ((cornerZ (f j)).2 - (cornerZ (f i)).2) -
    ((cornerZ (f (following i))).2 - (cornerZ (f i)).2) *
      ((cornerZ (f j)).1 - (cornerZ (f i)).1)

theorem optimum {n : ℕ} (hn : 1 < n) (w : Fin n → Fin 5) (hi : Injective w)
    (ha : 0 < areaZ w) (hedge : edgesZ w) (hc : ∀ f, certificate f w) :
    uniqueOptimum region n := by
  refine ⟨v ∘ w, ⟨v_inj.comp hi, fun j => boundary (w j), ?_, ?_⟩, ?_⟩
  · rw [← area_cast]; exact_mod_cast ha
  · intro i j
    dsimp [v, Function.comp_def]
    exact_mod_cast hedge i j
  · intro q hq
    have hclosed := (Set.finite_range v).isClosed_convexHull ℝ
    have h := hullGood hn w hc q (fun i => hclosed.frontier_subset (hq.2.1 i))
    exact ⟨h.1, fun he => (h.2 he).2⟩

end OMA.Mo490949

open OMA.Mo490949

theorem OMA.solution : type_of% @OMA.S_mo_490949.main := by
  classical
  let vertices := Finset.univ.image v
  have hs : (vertices : Set Point) = range v := by simp [vertices]
  have hcard : vertices.card = 5 := by simp [vertices, Finset.card_image_of_injective _ v_inj]
  refine ⟨region, convex_convexHull _ _, hasInterior, Or.inr ⟨vertices, ?_, ?_, ?_⟩⟩
  · rw [hs]; rfl
  · intro x hx
    rw [hs]
    obtain ⟨i,rfl⟩ := hs.subset hx
    exact actual_corner i
  · intro n hn hm
    rw [hcard] at hm
    interval_cases n
    · exact optimum (by decide) win3 (by unfold Function.Injective; decide)
        (by decide) (by unfold edgesZ; decide) cert3
    · exact optimum (by decide) win4 (by unfold Function.Injective; decide)
        (by decide) (by unfold edgesZ; decide) cert4
