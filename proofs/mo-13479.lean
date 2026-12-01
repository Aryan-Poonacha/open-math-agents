import OMAStatements.S_mo_13479

namespace DoubleOrigin
open Set Topology

inductive Line
  | point : ℝ → Line
  | extra : Line
deriving Nonempty

noncomputable def chart (b : Bool) (x : ℝ) : Line :=
  if x = 0 ∧ b = true then .extra else .point x

def proj : Line → ℝ
  | .point x => x
  | .extra => 0

theorem section_proj (b : Bool) (x : ℝ) : proj (chart b x) = x := by
  unfold chart; split_ifs with h
  · exact h.1.symm
  · rfl
theorem eq_charts (b c : Bool) (x : ℝ) :
    chart b x = chart c x ↔ b = c ∨ x ≠ 0 := by
  by_cases hx : x=0 <;> cases b <;> cases c <;> simp [chart,hx]
noncomputable instance : TopologicalSpace Line := ⨆ b : Bool, TopologicalSpace.coinduced (chart b) inferInstance

theorem opens {s : Set Line} : IsOpen s ↔ ∀ b, IsOpen (chart b ⁻¹' s) := by
  exact isOpen_iSup_iff
theorem cont (b : Bool) : Continuous (chart b) := ⟨fun _ hs => opens.mp hs b⟩
theorem emb (b : Bool) : IsOpenEmbedding (chart b) := by
  have inj : Function.Injective (chart b) := (show Function.LeftInverse proj (chart b) from section_proj b).injective
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (cont b) inj
  intro u hu
  apply opens.mpr
  intro c
  by_cases hc : b=c
  · subst c; simpa [Set.preimage_image_eq _ inj] using hu
  · have h : chart c ⁻¹' (chart b '' u) = u \ {0} := by
      ext x
      constructor
      · rintro ⟨y,hy,e⟩
        have he := congrArg proj e
        simp only [section_proj] at he
        subst y; exact ⟨hy,((eq_charts b c x).mp e).resolve_left hc⟩
      · rintro ⟨hx,hn⟩
        exact ⟨x,hx,(eq_charts b c x).mpr (.inr hn)⟩
    rw [h]; exact hu.sdiff isClosed_singleton

theorem cover (z : Line) : ∃ b : Bool, z ∈ range (chart b) := by
  cases z with
  | point x => exact ⟨false,x,by simp [chart]⟩
  | extra => exact ⟨true,0,by simp [chart]⟩

instance : ConnectedSpace Line where
  toNonempty := ⟨.extra⟩
  isPreconnected_univ := by
    have h : range (chart false) ∪ range (chart true) = univ := by
      apply eq_univ_of_forall
      intro z; obtain ⟨b,hm⟩ := cover z
      cases b with
      | false => exact Or.inl hm
      | true => exact Or.inr hm
    rw [← h]
    apply IsPreconnected.union (s := range (chart false)) (t := range (chart true)) (.point 1 : Line) ⟨1,by simp [chart]⟩ ⟨1,by simp [chart]⟩
    · exact (isConnected_range (cont false)).isPreconnected
    · exact (isConnected_range (cont true)).isPreconnected

theorem localProj : IsLocalHomeomorph proj := by
  apply IsLocalHomeomorph.mk
  intro z; obtain ⟨b,hb⟩ := cover z
  let e := (emb b).toOpenPartialHomeomorph (chart b)
  have target : e.target = range (chart b) := (emb b).toOpenPartialHomeomorph_target _
  refine ⟨e.symm,(show z ∈ e.target by rwa [target]),?_⟩
  intro x hx
  change x ∈ e.target at hx
  rw [target] at hx
  obtain ⟨r,rfl⟩ := hx
  exact (section_proj b r).trans ((emb b).toOpenPartialHomeomorph_left_inv (f := chart b)).symm

noncomputable def euclid : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
  (Homeomorph.funUnique (Fin 1) ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm.toHomeomorph
end DoubleOrigin

open DoubleOrigin in
theorem OMA.solution : type_of% @OMA.S_mo_13479.main := by
  intro h
  let f := euclid ∘ proj
  have hs : Function.Surjective f := euclid.surjective.comp (fun t => ⟨.point t,rfl⟩)
  have hc := h 1 Line f (euclid.isLocalHomeomorph.comp localProj) hs
  have he : f ∘ chart false = f ∘ chart true := by
    ext x; simp [f,Function.comp_def,section_proj]
  have eqn := congrFun (hc.eq_of_comp_eq (cont false) (cont true) he 1 (by simp [chart])) 0
  simp [chart] at eqn
