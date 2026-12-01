import OMAStatements.S_mo_87775

open Module LinearMap

private theorem dims_surj {k A B : Type*} [Field k] [AddCommGroup A] [Module k A]
    [FiniteDimensional k A] [AddCommGroup B] [Module k B]
    (f : A →ₗ[k] B) (hf : Function.Surjective f) :
    finrank k B + finrank k (ker f) = finrank k A := by
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_87775.main := by
  classical
  intro k _ V _ _ _ r n hn hV m hm hs
  let d (i : Fin n) := r+1-m i
  have hd (i) : d i + m i = r+1 := Nat.sub_add_cancel (hm i)
  have hsum : ∑ i, d i = r := by
    have h : (∑ i, d i) + ∑ i, m i = n * (r+1) := by
      rw [← Finset.sum_add_distrib]
      simp [hd]
    rw [hs, Nat.mul_add, Nat.mul_one] at h
    have hn' : n = (n-1)+1 := by omega
    have he : n*r = (n-1)*r+r := by rw [← Nat.add_one_mul, ← hn']
    omega
  constructor
  · let B := (i : Fin n) → Fin (d i) → k
    have hB : finrank k B = r := by
      simpa [B, finrank_pi_fintype, finrank_pi] using hsum
    let e : V ≃ₗ[k] k × B := LinearEquiv.ofFinrankEq _ _ (by simp [finrank_prod, hV, hB, add_comm])
    let T : V →ₗ[k] B := (LinearMap.snd k k B).comp e.toLinearMap
    have hT : Function.Surjective T := by
      intro b
      exact ⟨e.symm (0,b), by simp [T]⟩
    let P (i : Fin n) : V →ₗ[k] (Fin (d i) → k) := (LinearMap.proj i).comp T
    refine ⟨fun i => ker (P i), ?_, ?_⟩
    · intro i
      have hi := dims_surj (P i) ((LinearMap.proj_surjective (R := k) (φ := fun j : Fin n => Fin (d j) → k) i).comp hT)
      rw [finrank_pi, Fintype.card_fin, hV] at hi
      exact Nat.add_left_cancel (hi.trans (hd i).symm)
    · have he : (⨅ i, ker (P i)) = ker T := (ker_pi P).symm
      have hi := dims_surj T hT
      rw [hB,hV] at hi
      rw [he]
      omega
  · rintro p ⟨U,hU,hp⟩
    let q : V →ₗ[k] ((i : Fin n) → V ⧸ U i) := LinearMap.pi (fun i => (U i).mkQ)
    have he : ker q = ⨅ i, U i := by simp [q, ker_pi]
    have hdq (i) : finrank k (V ⧸ U i) = d i := by
      have h := (U i).finrank_quotient_add_finrank
      rw [hU, hV] at h
      have := hd i
      omega
    have hcod : finrank k ((i : Fin n) → V ⧸ U i) = r := by
      simpa only [finrank_pi_fintype, hdq] using hsum
    have hle := q.range.finrank_le
    have hdim := q.finrank_range_add_finrank_ker
    rw [hcod] at hle
    rw [he,hV] at hdim
    omega
