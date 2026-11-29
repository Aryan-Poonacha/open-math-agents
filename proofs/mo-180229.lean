import OMAStatements.S_mo_180229

open Filter Topology Set OMA.S_mo_180229

private def rows (a : Set ℕ) (n : ℕ) : Set ℕ := {j | Nat.pair n j ∈ a}

private theorem rows_onto (s : ℕ → Set ℕ) : ∃ a, rows a = s := by
  refine ⟨{k | k.unpair.2 ∈ s k.unpair.1}, ?_⟩
  funext n
  ext j
  simp [rows,Nat.unpair_pair]

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem hasLimit (s : ℕ → Set ℕ) (x : B (Set ℕ) 𝕜) :
    ∃ v : 𝕜, ‖v‖ ≤ ‖x‖ ∧ Tendsto (fun n => x (s n)) (hyperfilter ℕ) (𝓝 v) := by
  let U := (hyperfilter ℕ).map (fun n => x (s n))
  have hB : Metric.closedBall (0:𝕜) ‖x‖ ∈ U := by
    change ∀ᶠ n in hyperfilter ℕ, x (s n) ∈ Metric.closedBall (0:𝕜) ‖x‖
    apply Filter.Eventually.of_forall
    intro n
    simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero x (s n)
  obtain ⟨v,hv,H⟩ := (isCompact_closedBall (0:𝕜) ‖x‖).ultrafilter_le_nhds' U hB
  exact ⟨v,by simpa using hv,H⟩

private noncomputable def coord (s : ℕ → Set ℕ) : B (Set ℕ) 𝕜 →ₗ[𝕜] 𝕜 where
  toFun x := (hasLimit s x).choose
  map_add' x y := tendsto_nhds_unique (hasLimit s (x+y)).choose_spec.2
    ((hasLimit s x).choose_spec.2.add (hasLimit s y).choose_spec.2)
  map_smul' c x := tendsto_nhds_unique (hasLimit s (c • x)).choose_spec.2
    ((hasLimit s x).choose_spec.2.const_smul c)

private noncomputable def rowMap (a : Set ℕ) : B (Set ℕ) 𝕜 →ₗ[𝕜] 𝕜 := by
  classical
  exact if Function.Injective (rows a) then coord (rows a) else 0

private theorem boundRow (a : Set ℕ) (x : B (Set ℕ) 𝕜) : ‖rowMap (𝕜 := 𝕜) a x‖ ≤ ‖x‖ := by
  classical
  unfold rowMap
  split
  · exact (hasLimit (rows a) x).choose_spec.1
  · simp

private noncomputable def operatorL : B (Set ℕ) 𝕜 →ₗ[𝕜] B (Set ℕ) 𝕜 where
  toFun x := ⟨fun a => rowMap (𝕜 := 𝕜) a x, memℓp_infty ⟨‖x‖,by rintro _ ⟨a,rfl⟩; exact boundRow a x⟩⟩
  map_add' x y := by ext a; exact map_add (rowMap (𝕜 := 𝕜) a) x y
  map_smul' c x := by ext a; exact map_smul (rowMap (𝕜 := 𝕜) a) c x

private noncomputable def operatorC : B (Set ℕ) 𝕜 →L[𝕜] B (Set ℕ) 𝕜 :=
  operatorL.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact lp.norm_le_of_forall_le (norm_nonneg x) (fun a => boundRow a x))

theorem OMA.solution : type_of% @OMA.S_mo_180229.main := by
  classical
  intro 𝕜 _
  have hunc : Uncountable (Set ℕ) := by
    apply not_countable_iff.mp
    intro hc
    obtain ⟨f,hf⟩ := exists_surjective_nat (Set ℕ)
    exact Function.cantor_surjective f hf
  refine ⟨Set ℕ,hunc,operatorC,?_,?_⟩
  · intro x hx
    ext a
    change rowMap (𝕜 := 𝕜) a x = 0
    by_cases hi : Function.Injective (rows a)
    · rw [rowMap,if_pos hi]
      exact tendsto_nhds_unique (hasLimit (rows a) x).choose_spec.2
        ((hx.comp hi.tendsto_cofinite).mono_left hyperfilter_le_cofinite)
    · simp [rowMap,hi]
  · rintro ⟨M,hm,hkill⟩
    have hinf : M.Infinite := fun h => hm h.countable
    let e := hinf.natEmbedding M
    let s (n : ℕ) : Set ℕ := (e n).val
    obtain ⟨a,ha⟩ := rows_onto s
    have hi : Function.Injective (rows a) := ha ▸ Subtype.val_injective.comp e.injective
    let x : B (Set ℕ) 𝕜 := ⟨fun i => if i ∈ M then 1 else 0,
      memℓp_infty ⟨1,by rintro _ ⟨i,rfl⟩; by_cases hi : i ∈ M <;> simp [hi]⟩⟩
    have hk := hkill x (by intro i hi; simp [x,hi])
    have hz := congrArg (fun y : B (Set ℕ) 𝕜 => y a) hk
    change rowMap (𝕜 := 𝕜) a x = 0 at hz
    rw [rowMap,if_pos hi] at hz
    have hconst : (fun n => x (rows a n)) = fun _ : ℕ => (1 : 𝕜) := by
      funext n
      simp [ha,x,s,(e n).property]
    have ht := (hasLimit (rows a) x).choose_spec.2
    have ht1 : Tendsto (fun n => x (rows a n)) (hyperfilter ℕ) (𝓝 (1:𝕜)) := by
      rw [hconst]; exact tendsto_const_nhds
    have h1 : coord (𝕜 := 𝕜) (rows a) x = 1 := tendsto_nhds_unique ht ht1
    exact one_ne_zero (h1.symm.trans hz)

