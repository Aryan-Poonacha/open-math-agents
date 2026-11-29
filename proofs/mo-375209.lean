import OMAStatements.S_mo_375209

open Polynomial OMA.S_mo_375209

namespace HenselCoarsening

variable {K : Type*} [Field K]

lemma small_mul {V : ValuationSubring K} {x y : K} (hx : x ∈ V.nonunits) (hy : y ∈ V) :
    x*y ∈ V.nonunits := by
  rw [V.mem_nonunits_iff, map_mul]
  exact (mul_le_of_le_one_right zero_le ((V.valuation_le_one_iff _).mpr hy)).trans_lt hx

lemma translated {V : ValuationSubring K} {P : K[X]} (hP : ∀ i, P.coeff i ∈ V)
    {a : K} (ha : a ∈ V) (i : ℕ) : (taylor a P).coeff i ∈ V := by
  let f := V.toSubring.subtype
  have hp : P ∈ Polynomial.lifts f := (lifts_iff_coeff_lifts P).mpr
    (fun i => ⟨⟨P.coeff i,hP i⟩,rfl⟩)
  obtain ⟨q,rfl⟩ := (mem_lifts P).mp hp
  let a' : V.toSubring := ⟨a,ha⟩
  have h := congrArg (fun p : K[X] => p.coeff i) (map_taylor q a' f)
  change _ = (taylor a (q.map f)).coeff i at h
  rw [← h,coeff_map]
  exact ((taylor a' q).coeff i).property

end HenselCoarsening

open HenselCoarsening in
theorem OMA.solution : type_of% @OMA.S_mo_375209.main := by
  intro K _ V W hVW hV
  by_cases heq : W ≤ V
  · rwa [le_antisymm heq hVW]
  have hw : ∃ x : K, x ∈ W ∧ x ∉ V := by
    by_contra! h
    exact heq (fun x hx => h x hx)
  obtain ⟨x,hxW,hxV⟩ := hw
  have hx : x ≠ 0 := fun h => hxV (h ▸ V.zero_mem)
  have hxi : x⁻¹ ∈ V.nonunits := V.inv_mem_nonunits_iff.mpr (Or.inr hxV)
  have incl : W.nonunits ≤ V.nonunits := ValuationSubring.nonunits_le_nonunits.mpr hVW
  intro P hP a he hd
  let e := P.eval a
  let d := P.derivative.eval a
  change e ∈ W.nonunits at he
  change W.valuation d = 1 at hd
  by_cases he0 : e = 0
  · exact ⟨a,by simp, he0⟩
  have hd0 : d ≠ 0 := by intro hh; simp [hh] at hd
  have hdi : d⁻¹ ∈ W := (W.valuation_le_one_iff _).mp (by simp [hd])
  let s := e*x*d⁻¹
  have hs0 : s ≠ 0 := mul_ne_zero (mul_ne_zero he0 hx) (inv_ne_zero hd0)
  have hs : s ∈ W.nonunits := small_mul (small_mul he hxW) hdi
  have hsW := ValuationSubring.nonunits_subset hs
  have hcancel : (s*d)⁻¹*e = x⁻¹ := by dsimp [s]; field_simp
  by_cases ha : a ∈ W
  · let Q := taylor a P
    let G := C ((s*d)⁻¹) * Q.comp (C s * X)
    have coeff (i : ℕ) : G.coeff i = (s*d)⁻¹ * (Q.coeff i * s^i) := by
      simp only [G,coeff_C_mul,comp_C_mul_X_coeff]
    have g0 : G.coeff 0 = x⁻¹ := by simpa [coeff,Q,e] using hcancel
    have g1 : G.coeff 1 = 1 := by
      rw [coeff,taylor_coeff_one,pow_one]
      change (s*d)⁻¹*(d*s) = 1
      field_simp
    have gcoeff (i : ℕ) : G.coeff i ∈ V := by
      match i with
      | 0 => rw [g0]; exact ValuationSubring.nonunits_subset hxi
      | 1 => rw [g1]; exact V.one_mem
      | j+2 =>
        rw [coeff]
        have eqn : (s*d)⁻¹*(Q.coeff (j+2)*s^(j+2)) =
            s*(Q.coeff (j+2)*s^j*d⁻¹) := by rw [pow_add]; field_simp
        rw [eqn]
        exact ValuationSubring.nonunits_subset (incl (small_mul hs
          (W.toSubring.mul_mem (W.toSubring.mul_mem (translated hP ha _) (W.toSubring.pow_mem hsW _)) hdi)))
    have ga0 : G.eval 0 ∈ V.nonunits := by rwa [← coeff_zero_eq_eval_zero,g0]
    have gd0 : V.valuation (G.derivative.eval 0) = 1 := by
      rw [← coeff_zero_eq_eval_zero,coeff_derivative]; simp [g1]
    obtain ⟨y,hy,hroot⟩ := hV G gcoeff 0 ga0 gd0
    refine ⟨s*y+a,?_,?_⟩
    · have hy' : -y ∈ W := hVW (ValuationSubring.nonunits_subset (by simpa using hy : -y ∈ V.nonunits))
      rw [show a-(s*y+a) = s*(-y) by ring]
      exact small_mul hs hy'
    · simpa [G,Q,eval_comp,taylor_eval,hs0,hd0] using hroot
  · have ha0 : a ≠ 0 := fun h => ha (h ▸ W.zero_mem)
    have hai : a⁻¹ ∈ W.nonunits := W.inv_mem_nonunits_iff.mpr (Or.inr ha)
    let c := a⁻¹*d⁻¹
    have hc : c ∈ W.nonunits := small_mul hai hdi
    have hc0 : c ≠ 0 := mul_ne_zero (inv_ne_zero ha0) (inv_ne_zero hd0)
    let G := C c * (X * P.comp (C s*X))
    have gcoeff (i : ℕ) : G.coeff i ∈ V := by
      cases i with
      | zero => simp [G]
      | succ j =>
        simp only [G,coeff_C_mul,coeff_X_mul,comp_C_mul_X_coeff]
        exact ValuationSubring.nonunits_subset (incl (small_mul hc (W.toSubring.mul_mem (hP _) (W.toSubring.pow_mem hsW _))))
    let z := a/s
    have hsz : s*z = a := by dsimp [z]; field_simp
    have geval (y : K) : G.eval y = c*(y*P.eval (s*y)) := by simp [G,eval_comp]
    have gz : G.eval z ∈ V.nonunits := by
      rw [geval,hsz]
      change c*(z*e) ∈ V.nonunits
      have hh : c*(z*e) = (s*d)⁻¹*e := by dsimp [c,z]; field_simp
      rwa [hh,hcancel]
    have hdiff : P.derivative.eval a ≠ 0 := hd0
    have gdz : V.valuation (G.derivative.eval z) = 1 := by
      have hder : G.derivative.eval z = 1+c*e := by
        simp [G,derivative_mul,derivative_comp,eval_comp,hsz]
        dsimp [z,c,d,e]
        field_simp [hdiff]
        ring
      rw [hder]
      exact V.valuation.map_one_add_of_lt (incl (small_mul hc (ValuationSubring.nonunits_subset he)))
    obtain ⟨y,hy,hroot⟩ := hV G gcoeff z gz gdz
    have hy0 : y ≠ 0 := by
      intro hy0
      have hzW : z ∈ W := hVW (ValuationSubring.nonunits_subset (by simpa [hy0] using hy : z ∈ V.nonunits))
      exact ha (hsz ▸ W.toSubring.mul_mem hsW hzW)
    refine ⟨s*y,?_,?_⟩
    · rw [← hsz,← mul_sub]
      exact small_mul hs (hVW (ValuationSubring.nonunits_subset hy))
    · simpa [geval,hc0,hy0] using hroot
