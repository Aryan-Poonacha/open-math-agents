import OMAStatements.S_mo_233317

namespace OMA.S_mo_233317

open Set

private def space : TopologicalSpace ℕ where
  IsOpen s := (0 ∈ s → sᶜ.Finite) ∧ (1 ∈ s → Ici 2 ⊆ s)
  isOpen_univ := by simp
  isOpen_inter s t hs ht := by
    refine ⟨fun h => ?_,fun h x hx => ⟨hs.2 h.1 hx, ht.2 h.2 hx⟩⟩
    rw [compl_inter]
    exact (hs.1 h.1).union (ht.1 h.2)
  isOpen_sUnion S hS := by
    constructor
    · rintro ⟨s,hs,hz⟩
      exact ((hS s hs).1 hz).subset (compl_subset_compl.mpr (subset_sUnion_of_mem hs))
    · rintro ⟨s,hs,ho⟩
      exact ((hS s hs).2 ho).trans (subset_sUnion_of_mem hs)

local instance : TopologicalSpace ℕ := space

private def U : Set ℕ := {1}ᶜ
private def V : Set ℕ := {0}ᶜ

private theorem openComplement (s : Finset ℕ) (h : 1 ∈ s) : IsOpen ((s : Set ℕ)ᶜ) :=
  ⟨fun _ => by simpa using s.finite_toSet,fun hi => (hi h).elim⟩

private theorem uOpen : IsOpen U := by
  simpa [U] using openComplement {1} (by simp)
private theorem vOpen : IsOpen V := by
  refine ⟨fun h => (h rfl).elim, fun _ x hx => ?_⟩
  change x ≠ 0
  change 2 ≤ x at hx
  omega

private theorem global : PreconnectedSpace ℕ := by
  apply preconnectedSpace_iff_clopen.mpr
  have full (s : Set ℕ) (hs : IsClopen s) (ho : 1 ∈ s) : s = univ := by
    have tail := hs.isOpen.2 ho
    have hz : 0 ∈ s := by
      by_contra hz
      have hf : s.Finite := by simpa using hs.compl.isOpen.1 hz
      exact (Ici_infinite (2:ℕ)) (hf.subset tail)
    apply eq_univ_of_forall
    intro n
    rcases n with _ | n
    · exact hz
    rcases n with _ | n
    · exact ho
    · exact tail (by change 2 ≤ n+2; omega)
  intro s hs
  by_cases h : 1 ∈ s
  · exact Or.inr (full s hs h)
  · left
    simpa using congrArg (fun A : Set ℕ => Aᶜ) (full sᶜ hs.compl h)

private def origin : U := ⟨0,by simp [U]⟩

private theorem originComponent : connectedComponent origin = {origin} := by
  apply le_antisymm _ (singleton_subset_iff.mpr mem_connectedComponent)
  intro x hx
  by_contra hn
  have hx0 : x.val ≠ 0 := fun hh => hn (Subtype.ext hh)
  have hx1 : x.val ≠ 1 := x.property
  have hIso : IsOpen ({x.val} : Set ℕ) :=
    ⟨fun h => (hx0 (Eq.symm h)).elim,fun h => (hx1 (Eq.symm h)).elim⟩
  let D : Set U := {v | v.val = x.val}
  have cl : IsClopen D := by
    constructor
    · apply isOpen_compl_iff.mp
      have H := (openComplement {1,x.val} (by simp)).preimage (continuous_subtype_val (p := fun n => n ∈ U))
      convert H using 1
      ext a
      have ha : a.val ≠ 1 := a.property
      simp [D,ha]
    · exact hIso.preimage continuous_subtype_val
  have hzero : origin ∈ Dᶜ := fun he => hx0 (Eq.symm (show (0:ℕ) = x.val from he))
  exact (cl.compl.connectedComponent_subset hzero hx) rfl

private theorem notLocal : ¬ LocallyConnectedSpace ℕ := by
  intro hl
  have hu := locallyConnectedSpace_iff_connectedComponentIn_open.mp hl U uOpen 0 origin.property
  rw [connectedComponentIn_eq_image (show (0:ℕ) ∈ U from origin.property)] at hu
  change IsOpen (Subtype.val '' connectedComponent origin) at hu
  rw [originComponent, image_singleton] at hu
  have hz : IsOpen ({0} : Set ℕ) := hu
  have hf := hz.1 (mem_singleton 0)
  exact (Ici_infinite (2:ℕ)) (hf.subset (fun n hn => by
    change n ≠ 0
    change 2 ≤ n at hn
    omega))

end OMA.S_mo_233317

open OMA.S_mo_233317 Set in
theorem OMA.solution : type_of% @OMA.S_mo_233317.main := by
  classical
  letI : TopologicalSpace ℕ := space
  letI : PreconnectedSpace ℕ := global
  let a : ConnectedComponents U → Bool := fun c => decide (c = .mk origin)
  refine ⟨ℕ,space,notLocal,U,V,uOpen,vOpen,?_,a,fun _ => false,?_,?_⟩
  · ext n
    by_cases h : n = 0 <;> simp [U,V,h]
  · intro y hu hv
    have hne : ConnectedComponents.mk (⟨y,hu⟩ : U) ≠ .mk origin := by
      intro he
      have hm := ConnectedComponents.coe_eq_coe'.mp he
      rw [originComponent] at hm
      exact hv (congrArg Subtype.val (mem_singleton_iff.mp hm))
    simp [a,hne]
  · rintro ⟨h,hU,hV⟩
    have left := hU origin
    have right := hV (⟨1,by simp [V]⟩ : V)
    have e : ConnectedComponents.mk origin.val = ConnectedComponents.mk (1:ℕ) := Subsingleton.elim _ _
    change h (.mk (1:ℕ)) = false at right
    rw [e,right] at left
    simpa [a] using left
