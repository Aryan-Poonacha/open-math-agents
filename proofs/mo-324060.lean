import OMAStatements.S_mo_324060

namespace OMA.S_mo_324060
open Subgroup Set RegularWreathProduct
private abbrev A := alternatingGroup (Fin 5)
private def a : A := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by simp [Equiv.Perm.mem_alternatingGroup,Equiv.Perm.sign_swap]⟩
private def b : A := ⟨Equiv.swap 0 4 * Equiv.swap 0 2, by simp [Equiv.Perm.mem_alternatingGroup,Equiv.Perm.sign_swap]⟩
private theorem nc : ¬ Commute a b := by change a*b ≠ b*a; decide
private theorem an : a ≠ 1 := by decide

private theorem generators : closure ({a,b} : Set A) = ⊤ := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let H := closure ({a,b} : Set A)
  have ha : a ∈ H := subset_closure (by simp)
  have hb : b ∈ H := subset_closure (by simp)
  have p2 := H.orderOf_dvd_natCard ha
  have p3 := H.orderOf_dvd_natCard hb
  have p5 := H.orderOf_dvd_natCard (H.mul_mem ha hb)
  rw [show orderOf a = 2 from orderOf_eq_prime (by decide) an] at p2
  rw [show orderOf b = 3 from orderOf_eq_prime (by decide) (by decide)] at p3
  rw [show orderOf (a*b) = 5 from orderOf_eq_prime (by decide) (by decide)] at p5
  have card : Nat.card A = 60 := by change Nat.card (alternatingGroup (Fin 5)) = _; rw [nat_card_alternatingGroup]; norm_num [Nat.factorial]
  have mul := H.card_mul_index
  rw [card] at mul
  have dvd : Nat.card H ∣ 60 := ⟨_,mul.symm⟩
  have pos := Nat.pos_of_dvd_of_pos dvd (by decide)
  have upper := Nat.le_of_dvd (by decide : 0 < 60) dvd
  have cases : Nat.card H = 30 ∨ Nat.card H = 60 := by omega
  rcases cases with h|h
  · rw [h] at mul
    have hnorm := H.normal_of_index_eq_two (by omega)
    exact hnorm.eq_bot_or_eq_top.resolve_left (fun he => an (mem_bot.mp (he ▸ ha)))
  · exact H.index_eq_one.mp (by rw [h] at mul; omega)

private theorem centerless {x : A} (h : ∀ y, x*y=y*x) : x=1 := by
  have hx : x ∈ Subgroup.center A := Subgroup.mem_center_iff.mpr fun y => (h y).symm
  rcases (inferInstance : (Subgroup.center A).Normal).eq_bot_or_eq_top with eq|eq
  · exact mem_bot.mp (eq ▸ hx)
  · have ha : a ∈ Subgroup.center A := eq ▸ mem_top _
    exact (nc ((Subgroup.mem_center_iff.mp ha b).symm)).elim

private abbrev Z := Multiplicative ℤ
private abbrev W := A ≀ᵣ Z
private def lamp (i : Z) : A →* W where
  toFun c := ⟨fun j => if j=i then c else 1,1⟩
  map_one' := by ext <;> simp
  map_mul' c d := by apply RegularWreathProduct.ext <;> simp <;> funext j <;> by_cases e : j=i <;> simp [e]
private theorem see (i : Z) (x : A) : (lamp i x).left i = x := by simp [lamp]
private theorem dark {i j : Z} (h : j≠i) (x : A) : (lamp i x).left j = 1 := by simp [lamp,h]
private theorem inject (i : Z) : Function.Injective (lamp i) := fun x y h =>
  (see i x).symm.trans ((congrArg (fun w : W => w.left i) h).trans (see i y))

private theorem conjLamp (w : W) (i : Z) (x : A) :
    w*lamp i x*w⁻¹ = lamp (w.right*i) (w.left (w.right*i)*x*(w.left (w.right*i))⁻¹) := by
  apply RegularWreathProduct.ext
  · funext j
    by_cases e : j=w.right*i
    · subst j; simp [lamp,mul_assoc]
    · have ne : w.right⁻¹*j ≠ i := fun h => e (eq_mul_of_inv_mul_eq h)
      simp [lamp,e,ne,mul_assoc]
  · simp [lamp]

private theorem separate {i j : Z} (h : i≠j) (x y : A) : Commute (lamp i x) (lamp j y) := by
  apply RegularWreathProduct.ext
  · funext k; by_cases e : k=i <;> simp_all [lamp,Ne.symm]
  · rfl

private def u : Z := Multiplicative.ofAdd 1
private theorem un : u ≠ 1 := by decide
private def t : W := inl u
private def s : W := lamp 1 a * lamp u b
private abbrev G := closure ({t,s} : Set W)
private theorem tm : t ∈ G := subset_closure (by simp)
private theorem sm : s ∈ G := subset_closure (by simp)

private theorem move (j i : Z) (x : A) : (inl j : W) * lamp i x * (inl j)⁻¹ = lamp (j*i) x := by
  simp [conjLamp]
private theorem shift (i : Z) : (inl i : W) ∈ G := by
  have eq : i = u ^ i.toAdd := by change i.toAdd = i.toAdd * 1; simp
  rw [eq,map_zpow]; exact G.zpow_mem tm _
private theorem move_mem (j i : Z) {x : A} (h : lamp i x ∈ G) : lamp (j*i) x ∈ G :=
  move j i x ▸ G.mul_mem (G.mul_mem (shift j) h) (G.inv_mem (shift j))

private theorem lamp_mem (i : Z) (x : A) : lamp i x ∈ G := by
  have comm := separate (Ne.symm un) a b
  have ha : lamp 1 a ∈ G := by
    have h := G.pow_mem sm 3
    simpa only [s,comm.mul_pow,← map_pow,show a^3=a by decide,show b^3=1 by decide,map_one,mul_one] using h
  have hb : lamp u b ∈ G := by
    have h := G.pow_mem sm 4
    simpa only [s,comm.mul_pow,← map_pow,show a^4=1 by decide,show b^4=b by decide,map_one,one_mul] using h
  have all : closure ({a,b} : Set A) ≤ G.comap (lamp 1) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro y (rfl|rfl)
    · exact ha
    · simpa using move_mem u⁻¹ u hb
  have h1 : lamp 1 x ∈ G := all (generators.symm ▸ mem_top x)
  simpa using move_mem i 1 h1

private def L (i : Z) : A →* G := (lamp i).codRestrict G (lamp_mem i)
private def T : G := ⟨t,tm⟩
private def S : G := ⟨s,sm⟩
private theorem gen : closure ({T,S} : Set G) = ⊤ := by
  have e : G.subtype ⁻¹' ({t,s} : Set W) = {T,S} := by
    ext x; simp only [mem_preimage,mem_insert_iff,mem_singleton_iff]
    exact or_congr ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩ ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  rw [← e]; exact closure_preimage_eq_top _

private theorem conjL (w : G) (i : Z) (x : A) :
    w*L i x*w⁻¹ = L (w.1.right*i) (w.1.left (w.1.right*i)*x*(w.1.left (w.1.right*i))⁻¹) :=
  Subtype.ext (conjLamp _ _ _)

private theorem sepL {i j : Z} (h : i≠j) (x y : A) : Commute (L i x) (L j y) :=
  Subtype.ext (separate h x y).eq

private theorem full {X : Type*} [Group X] {p q : X} (he : Subgroup.closure ({p,q} : Set X) = ⊤)
    (H : Subgroup X) (hp : p ∈ H) (hq : q ∈ H) (x : X) : x ∈ H := by
  have le : Subgroup.closure ({p,q} : Set X) ≤ H := (Subgroup.closure_le _).2 (by rintro y (rfl|rfl); exact hp; exact hq)
  exact le (he.symm ▸ mem_top x)

private theorem quotientCyclic (N : Subgroup G) [N.Normal] (hn : N ≠ ⊥) : IsCyclic (G ⧸ N) := by
  classical
  let f := QuotientGroup.mk' N
  by_cases hi : ∀ i, Function.Injective (f.comp (L i))
  · exfalso
    apply hn; apply le_antisymm _ bot_le
    intro w hw
    apply Subgroup.mem_bot.2
    have fw : f w = 1 := (QuotientGroup.eq_one_iff w).2 hw
    have cq (i : Z) (x : A) : f (L i x) = f (L (w.1.right*i) (w.1.left (w.1.right*i)*x*(w.1.left (w.1.right*i))⁻¹)) := by
      rw [← conjL,map_mul,map_mul,map_inv,fw]; simp
    have zero : w.1.right = 1 := by
      by_contra nz
      have c := (sepL (show w.1.right*1 ≠ 1 by simpa using nz) (w.1.left (w.1.right*1)*a*(w.1.left (w.1.right*1))⁻¹) b).map f
      rw [← cq 1 a] at c
      apply nc; apply hi 1
      change f (L 1 (a*b)) = f (L 1 (b*a))
      simpa only [map_mul] using c.eq
    apply Subtype.ext; apply RegularWreathProduct.ext
    · funext i
      apply centerless
      intro y
      have e := cq i y
      rw [zero,one_mul] at e
      have eq : y = w.1.left i * y * (w.1.left i)⁻¹ := hi i e
      exact (eq_mul_inv_iff_mul_eq.mp eq).symm
    · exact zero
  · push Not at hi
    obtain ⟨i,hi⟩ := hi
    have hker := (inferInstance : (f.comp (L i)).ker.Normal).eq_bot_or_eq_top
    have trivial := MonoidHom.ker_eq_top_iff.1 (hker.resolve_left fun h => hi ((f.comp (L i)).ker_eq_bot_iff.mp h))
    have kills (j : Z) (x : A) : f (L j x) = 1 := by
      let k := j*i⁻¹
      let w : G := ⟨inl k,shift k⟩
      have ce : w * L i x * w⁻¹ = L j x := by
        apply Subtype.ext; change (inl k : W) * lamp i x * (inl k)⁻¹ = lamp j x
        simpa [k,mul_assoc] using move k i x
      have atI : f (L i x) = 1 := DFunLike.congr_fun trivial x
      rw [← ce,map_mul,map_mul,map_inv,atI]; simp
    have fs : f S = 1 := by change f (L 1 a * L u b) = 1; simp [kills]
    apply isCyclic_iff_exists_zpowers_eq_top.2
    refine ⟨f T,top_unique fun y _ => ?_⟩
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N y
    exact full gen ((zpowers (f T)).comap f) (mem_zpowers _) (by change f S ∈ zpowers (f T); rw [fs]; exact one_mem _) x

private def displacement : G →* Z := RegularWreathProduct.rightHom.comp G.subtype
private def g : G := L 1 a

private theorem bad (h : G) (gen2 : closure ({g,h} : Set G) = ⊤) : False := by
  classical
  have nz : displacement h ≠ 1 := by
    intro e
    exact un (full gen2 displacement.ker (by rfl) e T)
  let orbit (m : ℤ) := h^m * g * (h^m)⁻¹
  have step (m : ℤ) : orbit (m+1) = h * orbit m * h⁻¹ := by
    simp only [orbit,← mul_zpow_self,mul_inv_rev]; group
  have stepInv (m : ℤ) : orbit (m-1) = h⁻¹ * orbit m * h := by
    have e := step (m-1); rw [Int.sub_add_cancel] at e
    rw [e]; group
  have site (m : ℤ) : (h^m : G).1.right = (displacement h)^m := (map_zpow displacement h m)
  have off (m : ℤ) (hm : m≠0) : (h^m : G).1.right*1 ≠ 1 := by
    rw [mul_one,site]
    change m * (displacement h).toAdd ≠ 0
    exact mul_ne_zero hm nz
  have comm (m : ℤ) : Commute g (orbit m) := by
    by_cases hm : m=0
    · subst m; simp [orbit,Commute.refl]
    · change Commute (L 1 a) (h^m * L 1 a * (h^m)⁻¹)
      rw [conjL]; exact sepL (off m hm).symm _ _
  let H := Subgroup.normalizer (range orbit)
  have hg : g ∈ H := by
    apply mem_set_normalizer_iff.mpr; intro x
    constructor
    · rintro ⟨m,rfl⟩; exact ⟨m,by rw [(comm m).eq]; group⟩
    · rintro ⟨m,he⟩; refine ⟨m,?_⟩
      calc orbit m = g⁻¹ * orbit m * g := by rw [(comm m).inv_left.eq]; group
           _ = x := by rw [he]; group
  have hh : h ∈ H := by
    apply mem_set_normalizer_iff.mpr; intro x
    constructor
    · rintro ⟨m,rfl⟩; exact ⟨m+1,step m⟩
    · rintro ⟨m,he⟩; exact ⟨m-1,by rw [stepInv,he]; group⟩
  have normal := full gen2 H hg hh (L 1 b)
  have gmem : g ∈ range orbit := ⟨0,by simp [orbit]⟩
  obtain ⟨m,he⟩ := (mem_set_normalizer_iff.mp normal g).mp gmem
  have eW := congrArg Subtype.val he
  have eq : (h^m : G).1 * lamp 1 a * ((h^m : G).1)⁻¹ = lamp 1 (b*a*b⁻¹) := by
    rw [map_mul,map_mul,map_inv]; exact eW
  by_cases hm : m=0
  · subst m; apply nc
    have e : a = b*a*b⁻¹ := inject 1 (by simpa using eq)
    exact eq_mul_inv_iff_mul_eq.mp e
  · rw [conjLamp] at eq
    have e := congrArg (fun w : W => w.left 1) eq
    rw [dark (off m hm).symm,see] at e
    apply an
    calc a = b⁻¹ * (b*a*b⁻¹) * b := by group
         _ = 1 := by rw [← e]; simp

end OMA.S_mo_324060

open OMA.S_mo_324060 in
theorem OMA.solution : type_of% @OMA.S_mo_324060.main := by
  intro claim
  have hp := (claim G ⟨T,S,gen⟩).2 quotientCyclic
  have hn : g ≠ 1 := by
    intro e
    apply an; apply inject 1
    exact (congrArg Subtype.val e).trans (map_one (lamp 1)).symm
  obtain ⟨h,he⟩ := hp g hn
  exact bad h he
