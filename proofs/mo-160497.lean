import OMAStatements.S_mo_160497

namespace TransversalBound

open OMA.S_mo_160497

abbrev B := ZMod 2

lemma binary (x : B) : x=0 ∨ x=1 := (by decide : ∀ z : Fin 2, z=0 ∨ z=1) x

lemma card_range' {G K : Type} [AddGroup G] [AddGroup K] (f : G →+ K)
    (sur : Function.Surjective f) : Nat.card f.range = Nat.card K :=
  Nat.card_congr (Equiv.ofBijective (fun x : f.range => (x:K)) ⟨Subtype.val_injective,
    fun y => ⟨⟨y,sur y⟩,rfl⟩⟩)

lemma spans {r : ℕ} (he : Even r) (S : AddSubgroup (Fin r → B))
    (h : ∀ i : Fin r, (fun j : Fin r => (1:B) + Pi.single (M := fun _ : Fin r => B) i (1:B) j) ∈ S) :
    S = ⊤ := by
  classical
  have ones : (fun _ : Fin r => (1:B)) ∈ S := by
    have hh := S.sum_mem (t:=Finset.univ) (fun i _ => h i)
    convert hh using 1
    funext j
    simp only [Finset.sum_apply,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [show (∑ i : Fin r, Pi.single (M := fun _ : Fin r => B) i (1:B) j) = 1 by simp [Pi.single_apply]]
    obtain ⟨u,hu⟩ := he
    rw [hu,Nat.cast_add]
    have zz : ∀ a : B, a+a=0 := by decide
    simp [zz]
  have single (i : Fin r) : Pi.single (M := fun _ : Fin r => B) i (1:B) ∈ S := by
    have hh := S.sub_mem (h i) ones
    simpa [Pi.sub_def] using hh
  apply top_unique
  intro v _
  rw [← Finset.univ_sum_single v]
  apply S.sum_mem
  intro i _
  rcases binary (v i) with hz|ho
  · simp [hz]
  · simpa [ho] using single i

lemma even_bound {a d r : ℕ} (att : attainable a d) (rd : r ≤ d) (ev : Even r) :
    2^r ∣ a := by
  classical
  obtain ⟨G,inst,fin,card,H,φ,h,idx,hh,hd,inter⟩ := att
  letI := Fintype.ofFinite G
  letI : H.Normal := by
    have ht := H.toSubgroup.normal_of_index_eq_two ((AddSubgroup.index_toSubgroup H).trans idx)
    exact ⟨fun x hx y => ht.conj_mem (Multiplicative.ofAdd x) hx (Multiplicative.ofAdd y)⟩
  have size : Nat.card (G ⧸ H) = 2 := H.index_eq_card.symm.trans idx
  let e : (G ⧸ H) ≃+ B := addEquivOfPrimeCardEq size (by simp)
  let χ : G →+ B := e.toAddMonoidHom.comp (QuotientAddGroup.mk' H)
  have kernel (x : G) : χ x = 0 ↔ x ∈ H := by
    change e (QuotientAddGroup.mk' H x) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective]
    exact QuotientAddGroup.eq_zero_iff x
  letI : Finite (AddAut G) := Finite.of_injective (fun (f : AddAut G) => (f : G → G)) DFunLike.coe_injective
  let O := orbit φ h
  let b : Fin r ↪ O := (Fin.castLEEmb (rd.trans (hd.trans_eq (Nat.card_eq_fintype_card)))).trans
    (Fintype.equivFin O).symm.toEmbedding
  choose n hn using fun i => (b i).property
  let L : G →+ (Fin r → B) := AddMonoidHom.pi fun j => χ.comp (n j • φ).symm.toAddMonoidHom
  have key (i j : Fin r) : L (b i).val j = 0 ↔ i=j := by
    change χ ((n j • φ).symm ((b i).val)) = 0 ↔ _
    rw [kernel]
    constructor
    · intro hi
      have hm : -(n j • φ) + n i • φ ∈ AddSubmonoid.multiples φ := by
        apply mem_multiples_iff_mem_zmultiples.mpr
        exact (AddSubgroup.zmultiples φ).add_mem ((AddSubgroup.zmultiples φ).neg_mem
          ((AddSubgroup.zmultiples φ).nsmul_mem (AddSubgroup.mem_zmultiples φ) _))
          ((AddSubgroup.zmultiples φ).nsmul_mem (AddSubgroup.mem_zmultiples φ) _)
      obtain ⟨k,hk⟩ := hm
      have hO : (n j • φ).symm ((b i).val) ∈ O := by
        refine ⟨k,?_⟩
        change (k • φ) h = _
        change k • φ = _ at hk
        rw [hk,← hn i]
        rfl
      have hit : (n j • φ).symm ((b i).val) = h := by
        have mem : (n j • φ).symm ((b i).val) ∈ orbit φ h ∩ (H : Set G) := ⟨hO,hi⟩
        rwa [inter,Set.mem_singleton_iff] at mem
      exact b.injective (Subtype.ext (((n j • φ).symm_apply_eq.mp hit).trans (hn j)))
    · rintro rfl
      simpa [← hn i] using hh
  have cover : L.range = ⊤ := by
    apply spans ev
    intro i
    refine ⟨(b i).val,?_⟩
    funext j
    by_cases eq : i=j
    · subst j
      rw [(key i i).mpr rfl]
      simp [show (1:B)+1=0 by decide]
    · have nz := mt (key i j).mp eq
      simpa [Pi.single_apply,eq,Ne.symm eq] using (binary _).resolve_left nz
  have hc := AddSubgroup.card_range_dvd L
  rw [card_range' L (AddMonoidHom.range_eq_top.mp cover),Nat.card_fun,Nat.card_fin,
    Nat.card_zmod,card] at hc
  exact hc


lemma index_two {G : Type} [AddGroup G] (f : G →+ B) (sur : Function.Surjective f) :
    f.ker.index = 2 := by rw [AddSubgroup.index_ker,card_range' f sur,Nat.card_zmod]

lemma trivial_case (a : ℕ) (ha : 0<a) (even : 2 ∣ a) : attainable a 1 := by
  obtain ⟨b,rfl⟩ := even
  haveI : NeZero b := ⟨by omega⟩
  let G := B × ZMod b
  let f : G →+ B := AddMonoidHom.fst _ _
  have h : Function.Surjective f := fun x => ⟨(x,0),rfl⟩
  refine ⟨G,inferInstance,inferInstance,by simp [G,Nat.card_prod],f.ker,0,0,index_two f h,
    f.ker.zero_mem,?_,?_⟩
  · simp [orbit]
  · simp [orbit, Set.singleton_inter_of_mem f.ker.zero_mem]

abbrev Ix (k : ℕ) := ZMod (2*k+1)
def par (k : ℕ) : (Ix k → B) →+ B where
  toFun v := ∑ i, v i
  map_zero' := by simp
  map_add' v w := Finset.sum_add_distrib
abbrev E (k : ℕ) := (par k).ker

lemma e_card (k : ℕ) : Nat.card (E k) = 2^(2*k) := by
  classical
  have sur : Function.Surjective (par k) := fun x => ⟨Pi.single 0 x,by simp [par,Pi.single_apply]⟩
  have h := (par k).ker.card_mul_index
  rw [index_two _ sur,Nat.card_fun,Nat.card_zmod,Nat.card_zmod,pow_succ] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0<2) h

def hole {k : ℕ} (p : Ix k) : E k :=
  ⟨fun i => (1:B) + Pi.single (M := fun _ : Ix k => B) p (1:B) i,by
    change ∑ i, ((1:B)+Pi.single (M := fun _ : Ix k => B) p (1:B) i) = 0
    rw [Finset.sum_add_distrib]
    simp [Pi.single_apply,Ix,show (2:B)=0 by decide,show (1:B)+1=0 by decide]⟩

def slide {k : ℕ} (t : Ix k) (v : E k) : E k :=
  ⟨fun i => v.val (i+t),by
    change (∑ i, v.val (i+t)) = 0
    exact (Equiv.sum_comp (Equiv.addRight t) v.val).trans v.property⟩

def rot (k : ℕ) : E k ≃+ E k where
  toFun := slide (-1)
  invFun := slide 1
  left_inv v := by ext i; simp [slide]
  right_inv v := by ext i; simp [slide]
  map_add' _ _ := rfl

lemma move {k : ℕ} (p : Ix k) : rot k (hole p) = hole (p+1) := by
  apply Subtype.ext
  funext i
  change (1:B)+Pi.single (M := fun _ : Ix k => B) p (1:B) (i + -1) = 1+Pi.single (M := fun _ : Ix k => B) (p+1) (1:B) i
  simp [Pi.single_apply, ← sub_eq_add_neg, sub_eq_iff_eq_add, eq_sub_iff_add_eq,add_comm]

lemma attain_big (k b : ℕ) (hk : 0<k) (hb : 0<b) :
    attainable (2^(2*k)*b) (2*k+1) := by
  classical
  letI : NeZero b := ⟨hb.ne'⟩
  let G := E k × ZMod b
  let ω : AddAut G := (rot k).prodCongr (AddEquiv.refl (ZMod b))
  let v (p : Ix k) : G := (hole p,0)
  let f : G →+ B :=
    { toFun := fun g => g.1.val 0, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have fv (p : Ix k) : f (v p) = if p=0 then 0 else 1 := by
    change 1 + Pi.single (M := fun _ : Ix k => B) p (1:B) 0 = _
    by_cases h : p=0 <;> simp [h,Pi.single_apply,Ne.symm,show (1:B)+1=0 by decide]
  have nt : (1 : Ix k) ≠ 0 := by
    haveI : Fact (1 < 2*k+1) := ⟨by omega⟩
    exact one_ne_zero
  have sur : Function.Surjective f := by
    intro z; rcases binary z with h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨v 1,by simpa [h,nt] using fv 1⟩
  have powv (n : ℕ) : (n • ω) (v 0) = v (n : Ix k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul',AddAut.add_apply,ih,Nat.cast_succ]
      exact Prod.ext (move _) rfl
  have injv : Function.Injective v := by
    intro p q eq
    have hh := congrArg (fun z : G => z.1.val p) eq
    change 1 + Pi.single (M := fun _ : Ix k => B) p (1:B) p = 1+Pi.single (M := fun _ : Ix k => B) q (1:B) p at hh
    by_contra ne
    simp [Pi.single_apply,ne,Ne.symm ne] at hh
  let O := orbit ω (v 0)
  have memO (p : Ix k) : v p ∈ O :=
    ⟨p.val,(powv p.val).trans (congrArg v (ZMod.natCast_zmod_val _))⟩
  have size := Nat.card_le_card_of_injective (fun p : Ix k => (⟨v p,memO p⟩ : O))
    (fun _ _ h => injv (congrArg Subtype.val h))
  refine ⟨G,inferInstance,inferInstance,by change Nat.card (E k × ZMod b) = _; rw [Nat.card_prod,e_card,Nat.card_zmod],f.ker,ω,v 0,
    index_two _ sur,by simpa [AddMonoidHom.mem_ker] using fv 0,by simpa [Ix] using size,?_⟩
  ext w
  constructor
  · rintro ⟨⟨n,he⟩,hn⟩
    have ew : w = v (n:Ix k) := he.symm.trans (powv n)
    rw [ew] at hn ⊢
    change f (v (n:Ix k)) = 0 at hn
    rw [fv] at hn
    split at hn
    next eq => simp [eq]
    next => exact False.elim (one_ne_zero hn)
  · rintro rfl
    exact ⟨memO 0,by simpa [AddMonoidHom.mem_ker] using fv 0⟩


end TransversalBound

open OMA.S_mo_160497 TransversalBound

theorem OMA.solution : type_of% @OMA.S_mo_160497.main := by
  intro a
  split
  next ha =>
    let k := a.factorization 2 / 2
    change IsGreatest {d | attainable a d} (2*k+1)
    constructor
    · by_cases hk : k=0
      · simpa [hk] using trivial_case a ha.1 ha.2
      have dvd : 2^(2*k) ∣ a := (Nat.prime_two.pow_dvd_iff_le_factorization ha.1.ne').mpr
        (by dsimp [k]; omega)
      obtain ⟨b,hb⟩ := dvd
      have bp : 0<b := by by_contra! hz; simp [show b=0 by omega] at hb; omega
      exact hb ▸ attain_big k b (Nat.pos_of_ne_zero hk) bp
    · intro d hd
      by_contra! h
      have dvd := even_bound (r := 2*k+2) hd (by omega) ⟨k+1,by omega⟩
      have e := (Nat.prime_two.pow_dvd_iff_le_factorization ha.1.ne').mp dvd
      dsimp [k] at e
      omega
  next ha =>
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro d ⟨G,inst,fin,hc,H,_,_,idx,_⟩
    apply ha
    rw [← hc]
    exact ⟨Nat.card_pos,idx ▸ H.index_dvd_card⟩

