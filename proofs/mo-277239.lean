import OMAStatements.S_mo_277239

namespace OMA.S_mo_277239
open Topology Set

private abbrev P := {s : Finset (Fin 4) // s.Nonempty ∧ ¬ ({0,1,2} : Finset (Fin 4)) ⊆ s}

private theorem step {X : Type*} [Preorder X] [TopologicalSpace X] [Topology.IsUpperSet X]
    (f g : C(X,X)) (h : ∀ x, f x ≤ g x) : f.Homotopic g := by
  classical
  refine ⟨{toFun := fun p => if p.1 = 0 then f p.2 else g p.2
           map_zero_left := by simp
           map_one_left := by simp
           continuous_toFun := ?_}⟩
  apply continuous_def.mpr
  intro U hu
  have eq : (fun p : unitInterval × X => if p.1=0 then f p.2 else g p.2) ⁻¹' U =
      (Set.univ ×ˢ (f ⁻¹' U)) ∪ (({0} : Set unitInterval)ᶜ ×ˢ (g ⁻¹' U)) := by
    ext ⟨t,x⟩
    by_cases ht : t=0
    · simp [ht]
    · simp [ht]; exact (Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hu) (h x)
  rw [eq]
  exact (isOpen_univ.prod (hu.preimage f.continuous)).union ((isClosed_singleton.isOpen_compl).prod (hu.preimage g.continuous))

set_option maxHeartbeats 2000000 in
private theorem obstructions : ∀ e : P,
    (∃ u v : P, u ≤ e ∧ v ≤ e ∧ ∀ w : P, ¬ (w ≤ u ∧ w ≤ v)) ∨
    (∃ u v : P, e ≤ u ∧ e ≤ v ∧ ∀ w : P, ¬ (u ≤ w ∧ v ≤ w)) := by
  letI : Fintype P := inferInstance
  letI : DecidableLE P := inferInstance
  decide

end OMA.S_mo_277239

open OMA.S_mo_277239 Topology in
theorem OMA.solution : type_of% @OMA.S_mo_277239.main := by
  letI : TopologicalSpace P := Topology.upperSet P
  let X := TopCat.of P
  let apex : P := ⟨{3},by decide⟩
  let joinA (s : P) : P := ⟨insert 3 s.val, Finset.insert_nonempty ..,by
    intro bad; apply s.property.2; intro i hi
    have h := bad hi
    exact (Finset.mem_insert.mp h).resolve_left (by intro e; subst i; exact absurd hi (by decide))⟩
  have mono : Monotone joinA := fun _ _ h => Finset.insert_subset_insert _ h
  let j : C(P,P) := ⟨joinA,Topology.IsUpperSet.monotone_iff_continuous.mp mono⟩
  have hj : (ContinuousMap.id P).Homotopic j := step _ _ (fun s => Finset.subset_insert 3 s.val)
  have hk : (ContinuousMap.const P apex).Homotopic j := step _ _ (fun s => Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..))
  refine ⟨X,(contractible_iff_id_nullhomotopic P).2 ⟨apex,hj.trans hk.symm⟩,?_⟩
  change ¬ ∃ (m : C(P × P,P)) (e : P), ∀ x, m (e,x) = x ∧ m (x,e) = x
  rintro ⟨m,e,unit⟩
  have left (x : P) : Monotone (fun y => m (x,y)) := Topology.IsUpperSet.monotone_iff_continuous.mpr (m.continuous.comp (continuous_const.prodMk continuous_id))
  have right (y : P) : Monotone (fun x => m (x,y)) := Topology.IsUpperSet.monotone_iff_continuous.mpr (m.continuous.comp (continuous_id.prodMk continuous_const))
  rcases obstructions e with ⟨u,v,hu,hv,h⟩|⟨u,v,hu,hv,h⟩
  · exact h (m (u,v)) ⟨(left u hv).trans_eq (unit u).2,(right v hu).trans_eq (unit v).1⟩
  · exact h (m (u,v)) ⟨(unit u).2.symm.trans_le (left u hv),(unit v).1.symm.trans_le (right v hu)⟩
