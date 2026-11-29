import OMAStatements.S_mo_341502

open Function Set MeasureTheory

def mo341502phi (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 ^ 3)

def mo341502A : Set (ℝ × ℝ) := {x : ℝ | Liouville x} ×ˢ (univ : Set ℝ)

theorem mo341502_iter (n : ℕ) (p : ℝ × ℝ) : (mo341502phi^[n] p).1 = p.1 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih]; rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_341502.main) := by
  intro h
  have hinj : Injective mo341502phi := by
    intro p q hpq
    simp only [mo341502phi, Prod.mk.injEq] at hpq
    exact Prod.ext hpq.1 ((Odd.pow_injective (R := ℝ) ⟨1, by norm_num⟩) hpq.2)
  have hcont : Continuous mo341502phi := by
    unfold mo341502phi; fun_prop
  have hnaff : ¬ ∃ g : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), ∀ x, mo341502phi x = g x := by
    rintro ⟨g, hg⟩
    have e1 : g.linear ((0:ℝ), (1:ℝ)) = ((0:ℝ), (1:ℝ)) := by
      have := g.linearMap_vsub ((0:ℝ), (1:ℝ)) ((0:ℝ), (0:ℝ))
      rw [← hg, ← hg] at this
      simpa [mo341502phi] using this
    have e2 : g.linear ((0:ℝ), (2:ℝ)) = ((0:ℝ), (8:ℝ)) := by
      have := g.linearMap_vsub ((0:ℝ), (2:ℝ)) ((0:ℝ), (0:ℝ))
      rw [← hg, ← hg] at this
      norm_num [mo341502phi] at this
      exact this
    have e3 : ((0:ℝ), (2:ℝ)) = (2:ℝ) • ((0:ℝ), (1:ℝ)) := by simp
    rw [e3, map_smul, e1] at e2
    norm_num at e2
  have hdense : Dense mo341502A := dense_liouville.prod dense_univ
  have hGδ : IsGδ mo341502A := by
    unfold mo341502A
    rw [Set.prod_univ]
    exact IsGδ.setOfPred_liouville.preimage continuous_fst
  have hA0 : (volume : Measure (ℝ × ℝ)) mo341502A = 0 := by
    unfold mo341502A
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_setOfPred_liouville, zero_mul]
  have hNA : ∀ p : ℝ × ℝ, (volume : Measure (ℝ × ℝ)) {p} = 0 := fun p => by
    refine measure_mono_null (t := {p.1} ×ˢ (univ : Set ℝ)) ?_ ?_
    · intro q hq
      rw [mem_singleton_iff] at hq
      subst hq
      exact Set.mem_prod.mpr ⟨rfl, trivial⟩
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp
  have hpos : ∀ U : Set (ℝ × ℝ), IsOpen U → U.Nonempty → 0 < (volume : Measure (ℝ × ℝ)) U :=
    fun U hU hne => hU.measure_pos volume hne
  have hfull := h (ℝ × ℝ) mo341502phi hinj hcont hnaff mo341502A hdense hGδ volume hNA hpos
  have horb : OMA.S_mo_341502.orb mo341502phi mo341502A ⊆ mo341502A := by
    intro p hp
    simp only [OMA.S_mo_341502.orb, mem_iUnion, mem_range] at hp
    obtain ⟨a, ha, n, rfl⟩ := hp
    unfold mo341502A at ha ⊢
    exact Set.mem_prod.mpr ⟨by rw [Set.mem_ofPred_eq, mo341502_iter]; exact (Set.mem_prod.mp ha).1,
      trivial⟩
  have h0 : (volume : Measure (ℝ × ℝ)) (OMA.S_mo_341502.orb mo341502phi mo341502A) = 0 :=
    measure_mono_null horb hA0
  have hle := measure_univ_le_add_compl (μ := (volume : Measure (ℝ × ℝ)))
    (OMA.S_mo_341502.orb mo341502phi mo341502A)
  rw [h0, hfull, zero_add] at hle
  exact absurd hle (not_le.mpr (hpos univ isOpen_univ univ_nonempty))
