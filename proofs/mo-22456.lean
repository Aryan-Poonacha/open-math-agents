import OMAStatements.S_mo_22456

namespace OMA.S_mo_22456
open CategoryTheory Opposite Set Filter Topology
open scoped Simplicial

private abbrev B (X : TopCat.{0}) := {f : X → ℕ // ∀ x, ∃ (U : Set X) (b : ℕ),
    IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, f y ≤ b}

private abbrev F : TopCat.{0}ᵒᵖ ⥤ Type where
  obj X := B X.unop
  map {X Y} g := ↾fun f => ⟨f.1 ∘ g.unop, fun y => by
    obtain ⟨U,b,ho,hy,hle⟩ := f.2 (g.unop y)
    exact ⟨g.unop ⁻¹' U,b,ho.preimage g.unop.hom.continuous,hy,fun _ he => hle _ he⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem descent (X : TopCat.{0}) (I : Type) (U : I → Set X)
    (cover : (⋃ i, U i) = univ)
    (hU : (∀ i, IsOpen (U i)) ∨ (Finite I ∧ ∀ i, IsClosed (U i))) : gluesCover F U := by
  classical
  intro s agree
  have hit (x : X) : ∃ i, x ∈ U i := mem_iUnion.1 (cover.symm ▸ mem_univ x)
  choose idx hi using hit
  let f (x : X) := (s (idx x)).1 ⟨x,hi x⟩
  have eq (i : I) (x : U i) : f x = (s i).1 x := by
    have h := congrArg (fun k : B (TopCat.of ↥(U (idx x) ∩ U i)) => k.1 ⟨x,hi x,x.2⟩) (agree (idx x) i)
    exact h
  have localOn (i : I) (x : X) (hx : x ∈ U i) : ∃ (O : Set X) (b : ℕ),
      IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, y ∈ U i → f y ≤ b := by
    obtain ⟨D,b,hD,hd,hb⟩ := (s i).2 ⟨x,hx⟩
    obtain ⟨O,ho,he⟩ := isOpen_induced_iff.mp hD
    refine ⟨O,b,ho,?_,?_⟩
    · rwa [← he] at hd
    · intro y hy hu
      rw [eq i ⟨y,hu⟩]
      exact hb ⟨y,hu⟩ (he ▸ hy)
  have bounded : ∀ x, ∃ (O : Set X) (b : ℕ), IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, f y ≤ b := by
    intro x
    rcases hU with hu|⟨_,hu⟩
    · obtain ⟨O,b,ho,hx,hb⟩ := localOn (idx x) x (hi x)
      exact ⟨O ∩ U (idx x),b,ho.inter (hu _),⟨hx,hi x⟩,fun y hy => hb y hy.1 hy.2⟩
    · have loc (i : I) : ∃ (O : Set X) (b : ℕ), IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, y ∈ U i → f y ≤ b := by
        by_cases hx : x ∈ U i
        · exact localOn i x hx
        · exact ⟨(U i)ᶜ,0,(hu i).isOpen_compl,hx,fun _ hy h => (hy h).elim⟩
      choose O b ho hx hb using loc
      letI := Fintype.ofFinite I
      refine ⟨⋂ i, O i,∑ i, b i,isOpen_iInter_of_finite ho,mem_iInter.2 hx,?_⟩
      intro y hy
      exact (hb (idx y) y (mem_iInter.1 hy _) (hi y)).trans (Finset.single_le_sum (fun i _ => Nat.zero_le (b i)) (Finset.mem_univ _))
  refine ⟨⟨f,bounded⟩,fun i => Subtype.ext (funext (eq i)),?_⟩
  intro g hg
  apply Subtype.ext; funext x
  exact congrArg (fun k : B (TopCat.of (U (idx x))) => k.1 ⟨x,hi x⟩) (hg (idx x))

private noncomputable abbrev K : SSet.{0} := (SSet.stdSimplex ⋙ SSet.toTop).op ⋙ F
private noncomputable abbrev R (n : SimplexCategory) := SSet.toTop.obj (SSet.stdSimplex.{0}.obj n)

private noncomputable def corner : R ⦋1⦌ :=
  SSet.toTop.map (SSet.stdSimplex.δ (n:=0) 1) (default : R ⦋0⦌)

private noncomputable def zeroVertex : K.obj (op ⦋0⦌) :=
  ⟨fun _ => 0,fun _ => ⟨univ,0,isOpen_univ,trivial,fun _ _ => le_rfl⟩⟩

open Classical in
private noncomputable def edge (n : ℕ) : K.obj (op ⦋1⦌) :=
  ⟨fun x => if x = corner then 0 else n,fun x => ⟨univ,n,isOpen_univ,trivial,fun y _ => by dsimp only; split <;> omega⟩⟩

private theorem face (n : ℕ) : K.δ 1 (edge n) = zeroVertex := by
  classical
  apply Subtype.ext; funext x
  change R ⦋0⦌ at x
  obtain rfl := Subsingleton.elim x (default : R ⦋0⦌)
  change (if corner = corner then 0 else n) = 0
  simp

private noncomputable def incl {n : SimplexCategory} (x : K.obj (op n)) : R n ⟶ SSet.toTop.obj K :=
  SSet.toTop.map (SSet.yonedaEquiv.symm x)

private theorem share (n : ℕ) : incl (edge n) corner = incl zeroVertex default := by
  have e := congrArg (fun f : SSet.stdSimplex.obj ⦋0⦌ ⟶ K => SSet.toTop.map f)
    (SSet.stdSimplex.δ_comp_yonedaEquiv_symm (edge n) 1)
  rw [face,Functor.map_comp] at e
  exact ConcreteCategory.congr_hom e (default : R ⦋0⦌)

private theorem nearby (O : Set (R ⦋1⦌)) (ho : IsOpen O) (hx : corner ∈ O) : ∃ t ∈ O, t ≠ corner := by
  by_contra! h
  have e : O = {corner} := Subset.antisymm (fun y hy => h y hy) (singleton_subset_iff.mpr hx)
  let E : (R ⦋1⦌) ≃ₜ unitInterval := (SimplexCategory.toTopHomeo _).trans stdSimplexHomeomorphUnitInterval
  have opn := E.isOpenMap _ (e ▸ ho : IsOpen ({corner} : Set (R ⦋1⦌)))
  rw [image_singleton] at opn
  exact singleton_ne_univ (E corner) (IsClopen.eq_univ ⟨isClosed_singleton,opn⟩ (singleton_nonempty _))

end OMA.S_mo_22456

open CategoryTheory Opposite Set OMA.S_mo_22456
open scoped Simplicial

theorem OMA.solution : type_of% @OMA.S_mo_22456.main := by
  intro claim
  obtain ⟨g,hg,_⟩ := claim F descent K (𝟙 K)
  obtain ⟨O,b,ho,hx,hb⟩ := g.2 (incl zeroVertex default)
  let j := incl (edge (b+1))
  have hc : j corner ∈ O := share (b+1) ▸ hx
  obtain ⟨t,ht,ne⟩ := nearby (j ⁻¹' O) (ho.preimage j.hom.continuous) hc
  have eq := congrArg (fun k : B (R ⦋1⦌) => k.1 t) (hg ⦋1⦌ (edge (b+1)))
  change g.1 (j t) = (edge (b+1)).1 t at eq
  have le := hb _ ht
  rw [eq] at le
  classical
  simpa [edge,ne] using le
