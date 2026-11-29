import OMAStatements.S_mo_400746

open MeasureTheory Set CategoryTheory

namespace IntervalMonoid

abbrev Ambient := ℝ × (ℝ → ℝ)

noncomputable def pulse (l r s c : ℝ) : Ambient :=
  (c, (Ico l r).indicator (fun _ => s))

-- A generator carries more cost than the length of its interval.
def atoms : Set Ambient :=
  {x | ∃ l r s c : ℝ, l ≤ r ∧ r-l < c ∧ x = pulse l r s c}

def M := AddSubmonoid.closure atoms

abbrev RingExample := AddMonoidAlgebra (ZMod 2) M

instance : CharP RingExample 2 := (Algebra.charP_iff (ZMod 2) RingExample 2).mp inferInstance

noncomputable def atom (l r s c : ℝ) (h : l ≤ r) (hc : r-l < c) : M :=
  ⟨pulse l r s c, AddSubmonoid.subset_closure ⟨l,r,s,c,h,hc,rfl⟩⟩

noncomputable def reserve (d : ℝ) (hd : 0 < d) : M :=
  atom 0 0 0 d le_rfl (by linarith)

lemma reserve_val (d : ℝ) (hd : 0 < d) : (reserve d hd).val = (d,0) := by
  simp [reserve, atom, pulse]
  rfl

noncomputable def mon (x : M) : RingExample := AddMonoidAlgebra.single x 1

lemma mon_add (x y : M) : mon (x+y) = mon x * mon y := by simp [mon]

lemma support_bound (x : M) : 0 ≤ x.val.1 ∧ volume (Function.support x.val.2) ≤ ENNReal.ofReal x.val.1 := by
  rcases x with ⟨x,hx⟩
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨l,r,s,c,hl,hr,rfl⟩ := hx
    refine ⟨by dsimp [pulse]; linarith, ?_⟩
    calc
      _ ≤ volume (Ico l r) := measure_mono Set.support_indicator_subset
      _ ≤ _ := by simpa [pulse, Real.volume_Ico] using ENNReal.ofReal_le_ofReal hr.le
  | zero => simp
  | add x y _ _ hx hy =>
    refine ⟨add_nonneg hx.1 hy.1, ?_⟩
    calc
      _ ≤ volume (Function.support x.2 ∪ Function.support y.2) :=
        measure_mono (Function.support_add _ _)
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal x.1 + ENNReal.ofReal y.1 := add_le_add hx.2 hy.2
      _ = _ := (ENNReal.ofReal_add hx.1 hy.1).symm

noncomputable def obstruction : M := atom 0 2 1 3 (by norm_num) (by norm_num)

lemma not_double (x : M) : x + x ≠ obstruction := by
  intro h
  have hc : x.val.1 + x.val.1 = 3 := congrArg (fun a : M => a.val.1) h
  have hsub : Ico (0 : ℝ) 2 ⊆ Function.support x.val.2 := by
    intro a ha hz
    have he := congrArg (fun z : M => z.val.2 a) h
    change x.val.2 a + x.val.2 a = (Ico 0 2).indicator (fun _ : ℝ => (1 : ℝ)) a at he
    simp [hz, ha] at he
  have hb := (measure_mono (μ := volume) hsub).trans (support_bound x).2
  rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_le_ofReal_iff (support_bound x).1] at hb
  linarith

lemma square_coeff (x : RingExample) : ((frobenius RingExample 2) x).coeff obstruction = 0 := by
  classical
  induction x using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add m r x _ _ ih =>
    rw [map_add]
    change ((AddMonoidAlgebra.single m r : RingExample)^2).coeff obstruction +
      ((frobenius RingExample 2) x).coeff obstruction = 0
    simp [pow_two, AddMonoidAlgebra.single_mul_single, not_double, ih]

lemma not_surjective : ¬ Function.Surjective (frobenius RingExample 2) := by
  rintro h
  obtain ⟨x,hx⟩ := h (mon obstruction)
  have hc := square_coeff x
  rw [hx] at hc
  simp [mon] at hc

lemma bisect (l r s c : ℝ) (h : l ≤ r) (hc : r-l < c) :
    atom l r s c h hc =
    atom l ((l+r)/2) s (c/2) (by linarith) (by linarith) +
    atom ((l+r)/2) r s (c/2) (by linarith) (by linarith) := by
  apply Subtype.ext
  apply Prod.ext
  · change c = c/2+c/2
    ring
  · funext x
    change (Ico l r).indicator (fun _ => s) x =
      (Ico l ((l+r)/2)).indicator (fun _ => s) x + (Ico ((l+r)/2) r).indicator (fun _ => s) x
    simp only [Set.indicator, mem_Ico]
    split_ifs <;> simp_all <;> linarith

lemma reserve_double (d : ℝ) (hd : 0 < d) :
    reserve d hd = reserve (d/2) (by positivity) + reserve (d/2) (by positivity) := by
  apply Subtype.ext
  simp [reserve_val, AddSubmonoid.coe_add, Prod.mk_add_mk]

lemma reserve_atom_double (l r s c d : ℝ) (h : l ≤ r) (hc : r-l < c)
    (hd : 0 < d) (hlen : r-l ≤ d) :
    reserve d hd + atom l r s c h hc =
      atom l r (s/2) ((d+c)/2) h (by linarith) + atom l r (s/2) ((d+c)/2) h (by linarith) := by
  apply Subtype.ext
  rw [AddSubmonoid.coe_add, AddSubmonoid.coe_add, reserve_val]
  apply Prod.ext
  · change d+c = (d+c)/2 + (d+c)/2
    ring
  · funext x
    change 0 + (Ico l r).indicator (fun _ => s) x =
      (Ico l r).indicator (fun _ => s/2) x + (Ico l r).indicator (fun _ => s/2) x
    by_cases hx : x ∈ Ico l r <;> simp [hx]

lemma reserve_atom (l r s c d : ℝ) (h : l ≤ r) (hc : r-l < c)
    (hd : 0 < d) (hcd : r-l < c-d) :
    atom l r s c h hc = reserve d hd + atom l r s (c-d) h hcd := by
  apply Subtype.ext
  rw [AddSubmonoid.coe_add, reserve_val]
  apply Prod.ext
  · change c = d + (c-d)
    ring
  · change _ = 0 + _
    rw [zero_add]
    rfl

variable {S : Type*} [CommRing S] (f g : RingExample →+* S)
  (sqagree : ∀ x : RingExample, f (x^2) = g (x^2))

include sqagree in
lemma agree_double (x : M) : f (mon (x+x)) = g (mon (x+x)) := by
  simpa [mon_add, pow_two] using sqagree (mon x)

include sqagree in
lemma agree_reserve (d : ℝ) (hd : 0 < d) : f (mon (reserve d hd)) = g (mon (reserve d hd)) := by
  rw [reserve_double d hd]
  apply agree_double _ _ sqagree

lemma transfer {t a b c d : S} (hab : t*a = t*b) (hcd : t*c = t*d) : t*(a*c) = t*(b*d) := by
  calc
    _ = (t*a)*c := by ring
    _ = (t*c)*b := by rw [hab]; ring
    _ = t*(b*d) := by rw [hcd]; ring

-- The same reserve factor can be used on both halves without cancelling it.
include sqagree in
lemma bounded_agree (d : ℝ) (hd : 0 < d) (j : ℕ) (l r s c : ℝ)
    (h : l ≤ r) (hc : r-l < c) (hlen : r-l ≤ 2^j*d) :
    f (mon (reserve d hd)) * f (mon (atom l r s c h hc)) =
    f (mon (reserve d hd)) * g (mon (atom l r s c h hc)) := by
  induction j generalizing l r s c with
  | zero =>
    have he := reserve_atom_double l r s c d h hc hd (by simpa using hlen)
    have hsq := agree_double f g sqagree (atom l r (s/2) ((d+c)/2) h (by linarith [show r-l ≤ d by simpa using hlen]))
    rw [← he, mon_add, map_mul, map_mul, ← agree_reserve f g sqagree] at hsq
    exact hsq
  | succ j ih =>
    rw [bisect l r s c h hc, mon_add, map_mul, map_mul]
    apply transfer
    · apply ih
      rw [pow_succ] at hlen
      linarith
    · apply ih
      rw [pow_succ] at hlen
      linarith

include sqagree in
lemma agree_atom (l r s c : ℝ) (h : l ≤ r) (hc : r-l < c) :
    f (mon (atom l r s c h hc)) = g (mon (atom l r s c h hc)) := by
  let d := (c-(r-l))/2
  have hd : 0 < d := by dsimp [d]; linarith
  have hcd : r-l < c-d := by dsimp [d]; linarith
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((r-l)/d) (show (1 : ℝ) < 2 by norm_num)
  rw [reserve_atom l r s c d h hc hd hcd, mon_add, map_mul, map_mul, ← agree_reserve f g sqagree]
  exact bounded_agree f g sqagree d hd j l r s (c-d) h hcd ((div_lt_iff₀ hd).mp hj).le

include sqagree in
lemma agree_all (x : M) : f (mon x) = g (mon x) := by
  rcases x with ⟨x,hx⟩
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨l,r,s,c,h,hc,rfl⟩ := hx
    exact agree_atom f g sqagree l r s c h hc
  | zero =>
    change f (mon 0) = g (mon 0)
    have h1 : mon 0 = 1 := rfl
    rw [h1, map_one, map_one]
  | add x y hx hy ihx ihy =>
    change f (mon (⟨x,hx⟩ + ⟨y,hy⟩)) = g (mon (⟨x,hx⟩ + ⟨y,hy⟩))
    rw [mon_add, map_mul, map_mul, ihx, ihy]

lemma epimorphic : CategoryTheory.Epi (CommRingCat.ofHom (frobenius RingExample 2)) := by
  constructor
  intro S f g heq
  have hs (x : RingExample) : f.hom (x^2) = g.hom (x^2) :=
    congrArg (fun h : CommRingCat.of RingExample ⟶ S => h.hom x) heq
  apply CommRingCat.hom_ext
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    exact RingHom.congr_fun (Subsingleton.elim (f.hom.comp AddMonoidAlgebra.singleZeroRingHom)
      (g.hom.comp AddMonoidAlgebra.singleZeroRingHom)) r
  · exact agree_all f.hom g.hom hs

end IntervalMonoid

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_400746.main) := by
  intro h
  exact IntervalMonoid.not_surjective (h 2 IntervalMonoid.RingExample IntervalMonoid.epimorphic)
