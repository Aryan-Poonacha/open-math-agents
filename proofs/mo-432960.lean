import OMAStatements.S_mo_432960

open Set Filter TopologicalSpace OMA.S_mo_432960
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_432960.main := by
  classical
  intro U f hinc
  have accum : ∃ b : Index, f b ∈ closure (f '' Iio b) := by
    by_contra! hn
    have pick (b : Index) : ∃ o : countableBasis (ℕ → ℝ),
        f b ∈ o.val ∧ ¬ (o.val ∩ (f '' Iio b)).Nonempty := by
      have h := hn b
      rw [(isBasis_countableBasis _).mem_closure_iff] at h
      push Not at h
      obtain ⟨o,ho,hb,he⟩ := h
      exact ⟨⟨o,ho⟩,hb,fun hh => hh.ne_empty he⟩
    choose B hp hmiss using pick
    have sep {a b : Index} (h : a < b) : B a ≠ B b := by
      intro he
      exact hmiss b ⟨f a,he ▸ hp a,⟨a,h,rfl⟩⟩
    have inj : Function.Injective B := fun a b hab => by
      rcases lt_trichotomy a b with h|h|h
      · exact (sep h hab).elim
      · exact h
      · exact (sep h hab.symm).elim
    have small := Cardinal.mk_le_aleph0_iff.mpr inj.countable
    rw [show Cardinal.mk Index = Cardinal.aleph 1 from Cardinal.mk_ord_toType _] at small
    exact Cardinal.aleph0_lt_aleph_one.not_ge small
  obtain ⟨b,hb⟩ := accum
  have cluster : MapClusterPt (f b) (𝓟 (Iio b)) f := by
    simpa only [MapClusterPt,map_principal] using mem_closure_iff_clusterPt.mp hb
  obtain ⟨F,hF,ht⟩ := mapClusterPt_iff_ultrafilter.mp cluster
  refine ⟨F,?_⟩
  apply mem_of_superset (le_principal_iff.mp hF)
  intro a ha
  apply mem_of_superset (hinc a b ha)
  intro n hn
  exact ((continuous_apply n).continuousAt.tendsto.comp ht) (Ioi_mem_nhds hn)
