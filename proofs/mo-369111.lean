import OMAStatements.S_mo_369111

open Set

namespace SlitSquare

abbrev Plane := ℝ × ℝ
def square : Set Plane := Icc (0:ℝ) 1 ×ˢ Icc 0 1
def slit : Set Plane := Icc (1/3:ℝ) (2/3) ×ˢ ({1/2} : Set ℝ)
def ambient : Set Plane := (Ioo (0:ℝ) 1 ×ˢ Iio 1) \ slit
def strip : Set Plane := Ioo (1/3:ℝ) (2/3) ×ˢ univ
def U : Set Plane := square ∩ ambient
def V : Set Plane := U ∩ strip
noncomputable def a : Plane := (1/4,0)
noncomputable def b : Plane := (3/4,0)
noncomputable def m : Plane := (1/2,0)

theorem open_ambient : IsOpen ambient :=
  (isOpen_Ioo.prod isOpen_Iio).sdiff (isClosed_Icc.prod isClosed_singleton)

theorem charU (p : Plane) : p ∈ U ↔
    0 < p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 ∧
      ¬ (1/3 ≤ p.1 ∧ p.1 ≤ 2/3 ∧ p.2 = 1/2) := by
  simp only [U,square,ambient,slit,mem_inter_iff,mem_prod,mem_Icc,mem_Ioo,
    mem_Iio,mem_sdiff,mem_singleton_iff]
  grind

theorem charV (p : Plane) : p ∈ V ↔ p ∈ U ∧ 1/3 < p.1 ∧ p.1 < 2/3 := by
  simp [V,strip]

theorem boundaryU : U ∩ frontier square = Ioo (0:ℝ) 1 ×ˢ ({0} : Set ℝ) := by
  ext p
  rw [mem_inter_iff,charU]
  simp only [square,frontier_prod_eq,frontier_Icc (show (0:ℝ) ≤ 1 by norm_num),
    isClosed_Icc.closure_eq,mem_union,mem_prod,mem_Icc,mem_Ioo,mem_insert_iff,mem_singleton_iff]
  grind

theorem boundaryV : V ∩ frontier square = Ioo (1/3:ℝ) (2/3) ×ˢ ({0} : Set ℝ) := by
  have he : V ∩ frontier square = (U ∩ frontier square) ∩ strip := by
    ext; simp only [V,mem_inter_iff]; tauto
  rw [he,boundaryU]
  ext p
  simp [strip]
  grind

def west : Set Plane := Ioo (0:ℝ) (1/3) ×ˢ Ico 0 1
def east : Set Plane := Ioo (2/3:ℝ) 1 ×ˢ Ico 0 1
def north : Set Plane := Ioo (0:ℝ) 1 ×ˢ Ioo (1/2) 1
def south : Set Plane := Ioo (0:ℝ) 1 ×ˢ Ico 0 (1/2)
def bypass : Set Plane := (west ∪ north) ∪ east

theorem rectangles : bypass ∪ south = U := by
  ext p
  rw [charU]
  simp only [bypass,west,east,north,south,mem_union,mem_prod,mem_Ioo,mem_Ico]
  grind

theorem connected_bypass : IsConnected bypass := by
  have hw : IsConnected west := (isConnected_Ioo (by norm_num)).prod (isConnected_Ico (by norm_num))
  have he : IsConnected east := (isConnected_Ioo (by norm_num)).prod (isConnected_Ico (by norm_num))
  have hn : IsConnected north := (isConnected_Ioo (by norm_num)).prod (isConnected_Ioo (by norm_num))
  have hw₁ : (west ∩ north).Nonempty := ⟨(1/4,3/4), by norm_num [west,north]⟩
  have hw₂ : ((west ∪ north) ∩ east).Nonempty := ⟨(3/4,3/4), by norm_num [west,north,east]⟩
  exact IsConnected.union hw₂ (IsConnected.union hw₁ hw hn) he

theorem connectedU : IsConnected U := by
  rw [← rectangles]
  apply IsConnected.union _ connected_bypass
  · exact (isConnected_Ioo (by norm_num)).prod (isConnected_Ico (by norm_num))
  · exact ⟨a,by norm_num [a,bypass,west,north,east,south]⟩

end SlitSquare

namespace SlitSquare

theorem a_out : a ∈ U \ V := by
  have ha : a ∈ U := (charU _).mpr (by norm_num [a])
  exact ⟨ha,fun h => by have hh := (charV _).mp h; norm_num [a] at hh⟩

theorem separates : b ∉ connectedComponentIn (U \ V) a := by
  intro hb
  have h := isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn a_out) hb continuous_fst.continuousOn
  obtain ⟨p,hp,hx⟩ := h (show (1/2:ℝ) ∈ Icc a.1 b.1 by norm_num [a,b])
  obtain ⟨hu,hv⟩ := connectedComponentIn_subset (U \ V) a hp
  exact hv ((charV _).mpr ⟨hu, by rw [hx]; norm_num⟩)

theorem below {p : Plane} (hp : p ∈ connectedComponentIn V m) : p.2 < 1/2 := by
  by_contra! hy
  have hm : m ∈ V := (charV _).mpr ⟨(charU _).mpr (by norm_num [m]),by norm_num [m]⟩
  have h := isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn hm) hp continuous_snd.continuousOn
  obtain ⟨z,hz,he⟩ := h (show (1/2:ℝ) ∈ Icc m.2 p.2 from ⟨by norm_num [m],hy⟩)
  obtain ⟨hu,hl,hr⟩ := (charV z).mp (connectedComponentIn_subset V m hz)
  exact ((charU z).mp hu).2.2.2.2 ⟨hl.le,hr.le,he⟩

theorem around : b ∈ connectedComponentIn (U \ connectedComponentIn V m) a := by
  have ha : a ∈ bypass := by norm_num [a,bypass,west,east,north]
  have hb : b ∈ bypass := by norm_num [b,bypass,west,east,north]
  apply connected_bypass.isPreconnected.subset_connectedComponentIn ha _ hb
  intro p hp
  refine ⟨rectangles ▸ (Or.inl hp : p ∈ bypass ∪ south), ?_⟩
  intro hcomp
  obtain ⟨_,hl,hr⟩ := (charV p).mp (connectedComponentIn_subset V m hcomp)
  have hy := below hcomp
  simp only [bypass,west,north,east,mem_union,mem_prod,mem_Ioo,mem_Ico] at hp
  grind

end SlitSquare

open SlitSquare in
theorem OMA.solution : type_of% @OMA.S_mo_369111.main := by
  dsimp only
  intro h
  apply h U V ⟨ambient,open_ambient,rfl⟩ connectedU boundaryU inter_subset_left
    ⟨ambient ∩ strip,open_ambient.inter (isOpen_Ioo.prod isOpen_univ),Set.inter_assoc ..⟩
    boundaryV separates around
