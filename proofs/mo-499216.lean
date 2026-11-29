import OMAStatements.S_mo_499216

open Set Topology Filter

private theorem upperAdd [t : TopologicalSpace ℤ] [Topology.IsUpperSet ℤ] :
    ContinuousAdd ℤ := by
  constructor
  rw [continuous_iff_continuousAt]
  rintro ⟨a,b⟩
  change Tendsto (fun p : ℤ × ℤ => p.1 + p.2) (𝓝 (a,b)) (𝓝 (a+b))
  rw [nhds_prod_eq, Topology.IsUpperSet.nhds_eq_principal_Ici,
    Topology.IsUpperSet.nhds_eq_principal_Ici, Topology.IsUpperSet.nhds_eq_principal_Ici,
    prod_principal_principal, tendsto_principal_principal]
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  change a + b ≤ u + v
  exact add_le_add (show a ≤ u from hu) (show b ≤ v from hv)

private theorem upperCompact [t : TopologicalSpace ℤ] [Topology.IsUpperSet ℤ] :
    WeaklyLocallyCompactSpace ℤ := by
  constructor
  intro z
  refine ⟨Ici z, ?_, ?_⟩
  · rw [← Topology.IsUpperSet.nhdsKer_singleton]
    exact isCompact_singleton.nhdsKer
  · rw [Topology.IsUpperSet.nhds_eq_principal_Ici]
    exact Subset.rfl

private noncomputable def width (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

private theorem notNormal [t : TopologicalSpace ℤ] [Topology.IsUpperSet ℤ] :
    ¬ NormalSpace (ℝ × ℤ) := by
  intro hnormal
  let H : Set (ℝ × ℤ) := {p | p.1 = 0}
  let F : Set (ℝ × ℤ) := ⋂ n : ℕ, {p | width n ≤ |p.1|} ∪ {p | p.2 ≤ -(n:ℤ)}
  have hH : IsClosed H := isClosed_eq continuous_fst continuous_const
  have hF : IsClosed F := by
    apply isClosed_iInter
    intro n
    apply IsClosed.union (isClosed_le continuous_const (continuous_abs.comp continuous_fst))
    exact (Topology.IsUpperSet.isClosed_iff_isLower.mpr (isLowerSet_Iic (-(n:ℤ)))).preimage continuous_snd
  have hd : Disjoint H F := by
    rw [Set.disjoint_left]
    rintro ⟨u,z⟩ hu hf
    change u = 0 at hu
    subst u
    obtain ⟨n, hn⟩ := exists_nat_gt (-z)
    have hn' := Set.mem_iInter.mp hf n
    change width n ≤ |(0:ℝ)| ∨ z ≤ -(n:ℤ) at hn'
    rcases hn' with h | h
    · have : 0 < width n := by unfold width; positivity
      exact (not_le.mpr this) (by simpa using h)
    · omega
  obtain ⟨U,V,hU,hV,hHU,hFV,hUV⟩ := hnormal.normal H F hH hF hd
  have hn : Tendsto (fun n : ℕ => (width n, (0 : ℤ))) atTop (𝓝 ((0:ℝ),(0:ℤ))) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
  have hev : ∀ᶠ n : ℕ in atTop, (width n,(0:ℤ)) ∈ U :=
    hn (hU.mem_nhds (hHU (show ((0:ℝ),(0:ℤ)) ∈ H from rfl)))
  obtain ⟨m,hm⟩ := hev.exists
  have hmem : (width m, -(m:ℤ)) ∈ F := by
    apply Set.mem_iInter.mpr
    intro n
    change width n ≤ |width m| ∨ -(m:ℤ) ≤ -(n:ℤ)
    by_cases hmn : m ≤ n
    · left
      have hy : 0 ≤ width m := by unfold width; positivity
      rw [abs_of_nonneg hy]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    · right
      omega
  have hs : IsOpen ((fun z : ℤ => (width m,z)) ⁻¹' V) :=
    hV.preimage (continuous_const.prodMk continuous_id)
  have hu := Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hs
  have hv : (width m, (0:ℤ)) ∈ V := hu (show -(m:ℤ) ≤ 0 by omega) (hFV hmem)
  exact Set.disjoint_left.mp hUV hm hv

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499216.main) := by
  intro h
  let : TopologicalSpace ℤ := Topology.upperSet ℤ
  have : Topology.IsUpperSet ℤ := ⟨rfl⟩
  have : ContinuousAdd ℤ := upperAdd
  have : WeaklyLocallyCompactSpace ℤ := upperCompact
  have : WeaklyLocallyCompactSpace (Multiplicative (ℝ × ℤ)) :=
    inferInstanceAs (WeaklyLocallyCompactSpace (ℝ × ℤ))
  exact notNormal (h (Multiplicative (ℝ × ℤ)))
