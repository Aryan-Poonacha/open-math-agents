import OMAStatements.S_mo_498459

open Filter UniformSpace Topology

namespace CompletionExample

abbrev CS := {s : ℕ → ℤ // CauchySeq s}

def zeros : CS := ⟨fun _ => 0, tendsto_const_nhds.cauchySeq⟩

def delayed (j : ℕ) : CS :=
  ⟨fun n => if n < j then 0 else 1, by
    apply Filter.Tendsto.cauchySeq (x := (1 : ℤ))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j] with n hn
    simp [hn.not_gt]⟩

lemma coordinates : Tendsto delayed atTop (𝓝 zeros) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro n
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop n] with j hj
  simp [delayed, zeros, hj]

end CompletionExample

open CompletionExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498459.main) := by
  intro h
  obtain ⟨q,hlim,hquot⟩ := h ℤ
  have hz : q zeros = Completion.coe' (0 : ℤ) :=
    tendsto_nhds_unique (hlim zeros) tendsto_const_nhds
  have hd (j : ℕ) : q (delayed j) = Completion.coe' (1 : ℤ) := by
    apply tendsto_nhds_unique (hlim (delayed j))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j] with n hn
    simp [delayed, hn.not_gt]
  have hconv := (hquot.continuous.tendsto zeros).comp coordinates
  have he : Completion.coe' (0 : ℤ) = Completion.coe' (1 : ℤ) := by
    rw [← hz]
    apply tendsto_nhds_unique hconv
    exact tendsto_const_nhds.congr (fun j => (hd j).symm)
  exact zero_ne_one (Completion.coe_injective ℤ he)
