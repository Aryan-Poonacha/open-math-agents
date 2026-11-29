import OMAStatements.S_mo_321909

open CategoryTheory CategoryTheory.Limits

namespace DenseMonadExample

abbrev B := Finset (Fin 4)

def objects : Finset B :=
  {{0}, {1}, {2}, {3}, {0, 2}, {1, 2}, Finset.univ}

abbrev A := ↥objects

def step (s : B) : B :=
  if s = {0} then {0, 2} else if s = {1, 2} then Finset.univ else s

def embed : A ⥤ B := (OrderEmbedding.subtype fun s => s ∈ objects).monotone.functor

def close (s : A) : A :=
  ⟨step s.val, (by decide : ∀ a : A, step a.val ∈ objects) s⟩

theorem closeMono : Monotone close :=
  fun {a b} => (by decide : ∀ a b : A, a ≤ b → close a ≤ close b) a b

def mon : CategoryTheory.Monad A where
  toFunctor := closeMono.functor
  η := { app := fun a => homOfLE ((by decide : ∀ b : A, b ≤ close b) a) }
  μ := { app := fun a => homOfLE ((by decide : ∀ b : A, close (close b) ≤ close b) a) }

def extend (s : B) := (objects.filter (fun a => a ⊆ s)).biUnion step

theorem extendMono : Monotone extend := by
  intro s t h i hi
  obtain ⟨a, ha, hai⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨ha, has⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, has.trans h⟩, hai⟩

def comparison : mon.toFunctor ⋙ embed ⟶ embed ⋙ extendMono.functor where
  app a := homOfLE (show step a.val ≤ extend a.val from fun i hi =>
    Finset.mem_biUnion.mpr ⟨a.val, Finset.mem_filter.mpr ⟨a.property, le_rfl⟩, hi⟩)

theorem dense : embed.IsDense where
  isDenseAt Y := by
    refine ⟨{ desc := fun s => homOfLE ?_, fac := fun _ _ => Subsingleton.elim _ _,
              uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩
    change Y ⊆ s.pt
    intro i hi
    let a : A := ⟨{i}, (by decide : ∀ k : Fin 4, ({k} : B) ∈ objects) i⟩
    let f : embed.obj a ⟶ Y := homOfLE (Finset.singleton_subset_iff.mpr hi)
    exact ((s.ι.app (CostructuredArrow.mk f)).le : ({i} : B) ⊆ s.pt) (Finset.mem_singleton_self i)

theorem kan : extendMono.functor.IsLeftKanExtension comparison := by
  refine ⟨⟨IsInitial.ofUniqueHom (fun y => StructuredArrow.homMk ?_ ?_) ?_⟩⟩
  · refine { app := fun s => homOfLE ?_ }
    change extend s ⊆ y.right.obj s
    intro i hi
    obtain ⟨a, ha, hai⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨ha, has⟩ := Finset.mem_filter.mp ha
    let a' : A := ⟨a, ha⟩
    exact ((y.hom.app a').le.trans (y.right.monotone has) : step a ⊆ y.right.obj s) hai
  · ext x
    apply Subsingleton.elim
  · intro y m
    ext x
    apply Subsingleton.elim

end DenseMonadExample

open DenseMonadExample

theorem OMA.solution : type_of% @OMA.S_mo_321909.main := by
  let : CompleteLattice B := Fintype.toCompleteLattice _
  refine ⟨A, inferInstance, B, inferInstance, inferInstance, embed,
    (by unfold embed; infer_instance),
    inferInstance, dense, mon, extendMono.functor, comparison, kan, ?_⟩
  rintro ⟨M, hM⟩
  let s : B := {0, 1}
  have h := (M.μ.app s).le
  change M.toFunctor.obj (M.toFunctor.obj s) ≤ M.toFunctor.obj s at h
  rw [hM] at h
  exact (by decide : ¬ extend (extend ({0, 1} : B)) ≤ extend ({0, 1} : B)) h
