import OMAStatements.S_mo_259250

open Filter OMA.S_mo_259250
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_259250.main := by
  let : CharP K 2 := charP_of_injective_ringHom (algebraMap (ZMod 2) K).injective 2
  constructor
  · intro x
    have eqn (h : K) : ((x+h)^2-x^2)/h = h := by
      rw [add_pow_char,add_sub_cancel_left]
      by_cases hh : h = 0
      · simp [hh]
      · field_simp
    simp only [eqn]
    exact tendsto_id.mono_left nhdsWithin_le_nhds
  · rintro ⟨U,hU,⟨x,hx⟩,hc⟩
    obtain ⟨γ,hγ⟩ := Valued.mem_nhds.mp (hU.mem_nhds hx)
    let v := (Valued.v (R := K))
    obtain ⟨a,ha⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective (.ofClass v) γ.val
    change v.restrict a = γ.val at ha
    have ha0 : a ≠ 0 := by intro hz; exact γ.ne_zero (by simpa [hz] using ha.symm)
    obtain ⟨t,ht⟩ := LaurentSeries.valuation_surjective (ZMod 2) (WithZero.exp (-1 : ℤ))
    have ht0 : t ≠ 0 := by intro hz; exact WithZero.exp_ne_zero (by simpa only [hz,map_zero] using ht.symm)
    have htv : v.restrict t < 1 := by
      rw [← map_one v.restrict, v.restrict_lt_iff, map_one]
      change Valued.v t < 1
      rw [ht, ← WithZero.exp_zero]
      exact WithZero.exp_lt_exp.mpr (by norm_num)
    have hx' : x+a*t ∈ U := by
      apply hγ
      change v.restrict (x+a*t-x) < γ.val
      rw [add_sub_cancel_left,map_mul,← ha]
      exact mul_lt_of_lt_one_right (v.restrict.pos_iff.mpr ha0) htv
    have he := hc (x+a*t) hx' x hx
    rw [add_pow_char] at he
    have : (a*t)^2 = 0 := by linear_combination he
    exact (pow_ne_zero 2 (mul_ne_zero ha0 ht0)) this
