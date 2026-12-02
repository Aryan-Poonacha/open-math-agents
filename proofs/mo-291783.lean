import OMAStatements.S_mo_291783

open Set OMA.S_mo_291783
namespace SplitLayers

private def P : Set (ℝ × ℝ) := Ioi 0 ×ˢ {1}
private abbrev Index := {x : ℝ // 0 < x ∧ Irrational x}
private def V (i : Index) : Set (ℝ × ℝ) := {i.val} ×ˢ univ
private def B := ⋃ i : Index, P ∪ V i
private def L : Set (ℝ × ℝ) := Iic 0 ×ˢ {0}
private def space := B ∪ L

private lemma rightMem {x y : ℝ} : (x,y) ∈ B ↔ 0 < x ∧ (y=1 ∨ Irrational x) := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    rcases hi with hp|hv
    · exact ⟨hp.1,Or.inl hp.2⟩
    · have hx : x=i.val := hv.1
      rw [hx]
      exact ⟨i.property.1,Or.inr i.property.2⟩
  · rintro ⟨hx,hy|hi⟩
    · obtain ⟨a,ha,hpos,_⟩ := exists_irrational_btwn (by norm_num : (0:ℝ)<1)
      exact mem_iUnion.mpr ⟨⟨a,hpos,ha⟩,Or.inl ⟨hx,hy⟩⟩
    · exact mem_iUnion.mpr ⟨⟨x,hx,hi⟩,Or.inr ⟨rfl,mem_univ _⟩⟩

private lemma connected : IsConnected space := by
  have hp : IsPreconnected P := isPreconnected_Ioi.prod (isPreconnected_singleton)
  have hv (i : Index) : IsPreconnected (V i) := isPreconnected_singleton.prod isPreconnected_univ
  have hb : IsPreconnected B := by
    apply isPreconnected_iUnion (s := fun i : Index => P ∪ V i)
    · exact ⟨(1,1),mem_iInter.mpr fun _ => Or.inl ⟨by norm_num,rfl⟩⟩
    · intro i
      exact (hp.union' ⟨(i.val,1),⟨i.property.1,rfl⟩,⟨rfl,mem_univ _⟩⟩ (hv i))
  let o : ℝ × ℝ := (0,0)
  have ho : o ∈ closure B := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨a,ha,ha0,haε⟩ := exists_irrational_btwn hε
    refine ⟨(a,0),rightMem.mpr ⟨ha0,Or.inr ha⟩,?_⟩
    simpa [o,Prod.dist_eq,Real.dist_eq,abs_of_pos ha0] using And.intro haε hε
  have hin : IsPreconnected (insert o B) :=
    hb.subset_closure (subset_insert _ _) (insert_subset ho subset_closure)
  have hl : IsPreconnected L := isPreconnected_Iic.prod isPreconnected_singleton
  have hoL : o ∈ L := ⟨show (0:ℝ) ≤ 0 from le_rfl,rfl⟩
  refine ⟨⟨o,Or.inr hoL⟩,?_⟩
  have hc := hin.union' ⟨o,mem_insert _ _,hoL⟩ hl
  have he : insert o B ∪ L = space := by
    ext z
    change (z ∈ insert o B ∨ z ∈ L) ↔ z ∈ B ∨ z ∈ L
    simp only [mem_insert_iff]
    grind
  rwa [he] at hc

private abbrev X := ↥space
private def U : Set X := {p | 1/2 < p.val.2 ∨ p.val.1 < -1}
private lemma openU : IsOpen U :=
  (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)).union
    (isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const)

private lemma nz (z : layers U) : z.val.2.val.1 ≠ z.val.1 := by
  obtain ⟨⟨h,p⟩,hz⟩ := z
  intro he
  change p.val.1 = h at he
  rcases hz with ⟨hh,hp⟩|⟨⟨k,hk⟩,hp⟩
  · change h = 0 at hh
    have hx : p.val.1 = 0 := he.trans hh
    have hy : p.val.2 = 0 := by
      rcases p.property with hb|hl
      · have hright := (rightMem.mp hb).1
        linarith
      · exact hl.2
    have hh' : closure U ⊆ {q : X | 1/2 ≤ q.val.2} ∪ {q : X | q.val.1 ≤ -1} := by
      apply closure_minimal _ ((isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val)).union
        (isClosed_le (continuous_fst.comp continuous_subtype_val) continuous_const))
      rintro q (ha|hb)
      · exact Or.inl ha.le
      · exact Or.inr hb.le
    rcases hh' hp with h'|h'
    · change 1/2 ≤ p.val.2 at h'; rw [hy] at h'; norm_num at h'
    · change p.val.1 ≤ -1 at h'; rw [hx] at h'; norm_num at h'
  · change h = ((k:ℝ)+1)⁻¹ at hk
    have hx := he.trans hk
    have hpos : 0 < p.val.1 := by rw [hx]; positivity
    rcases p.property with hb|hl
    · rcases (rightMem.mp hb).2 with hy|hi
      · exact hp (Or.inl (show 1/2 < p.val.2 by rw [hy]; norm_num))
      · apply hi.ne_rat ((k:ℚ)+1)⁻¹
        simpa using hx
    · exact (not_le_of_gt hpos) hl.1

end SplitLayers

open SplitLayers in
theorem OMA.solution : type_of% @OMA.S_mo_291783.main := by
  intro h
  letI : ConnectedSpace X := isConnected_iff_connectedSpace.mp connected
  let A : Set (layers U) := {z | z.val.1 < z.val.2.val.1}
  have cx : Continuous (fun z : layers U => z.val.2.val.1) := by fun_prop
  have ch : Continuous (fun z : layers U => z.val.1) := by fun_prop
  have cl : IsClopen A := by
    refine ⟨?_,isOpen_lt ch cx⟩
    have he : A = {z : layers U | z.val.1 ≤ z.val.2.val.1} := by
      ext z
      change (z.val.1 < z.val.2.val.1) ↔ (z.val.1 ≤ z.val.2.val.1)
      exact ⟨le_of_lt,fun hz => lt_of_le_of_ne hz (nz z).symm⟩
    rw [he]
    exact isClosed_le ch cx
  let p : X := ⟨(1,1),Or.inl (rightMem.mpr ⟨by norm_num,Or.inl rfl⟩)⟩
  let q : X := ⟨(-2,0),Or.inr ⟨by norm_num,rfl⟩⟩
  have hp : p ∈ U := Or.inl (by norm_num [p])
  have hq : q ∈ U := Or.inr (by norm_num [q])
  let z : layers U := ⟨(0,p),Or.inl ⟨rfl,subset_closure hp⟩⟩
  let w : layers U := ⟨(0,q),Or.inl ⟨rfl,subset_closure hq⟩⟩
  have hsub := h X U openU A cl ⟨z,by change 0 < (1:ℝ); norm_num,rfl⟩
  have bad := hsub (show w ∈ base U from rfl)
  change (0:ℝ) < -2 at bad
  norm_num at bad
