import OMAStatements.S_mo_264481

namespace OMA.S_mo_264481

open Submodule Module LinearMap
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private def orb (r : V ≃ₗ[F] V) (v : V) : Submodule F V :=
  span F (Set.range fun i : ℤ => (r ^ i) v)

private def pre (r : V ≃ₗ[F] V) (v : V) (n : ℕ) : Submodule F V :=
  span F (Set.range fun i : Fin n => (r ^ (i.val : ℤ)) v)

private theorem omem (r : V ≃ₗ[F] V) (v : V) (i : ℤ) : (r ^ i) v ∈ orb r v :=
  subset_span ⟨i,rfl⟩

private theorem pmem (r : V ≃ₗ[F] V) (v : V) {i n : ℕ} (h : i < n) : (r ^ (i : ℤ)) v ∈ pre r v n :=
  subset_span ⟨⟨i,h⟩,rfl⟩

private theorem pre_le (r : V ≃ₗ[F] V) (v : V) (n : ℕ) : pre r v n ≤ orb r v :=
  span_le.mpr (Set.range_subset_iff.mpr fun i => omem r v i.val)

private theorem pre_mono (r : V ≃ₗ[F] V) (v : V) {m n : ℕ} (h : m ≤ n) : pre r v m ≤ pre r v n :=
  span_le.mpr (Set.range_subset_iff.mpr fun i => pmem r v (i.isLt.trans_le h))

private theorem succ_pre (r : V ≃ₗ[F] V) (v : V) (n : ℕ) :
    pre r v (n+1) = pre r v n ⊔ F ∙ ((r ^ (n : ℤ)) v) := by
  apply le_antisymm
  · apply span_le.mpr ∘ Set.range_subset_iff.mpr
    intro i
    by_cases h : i.val < n
    · exact Submodule.mem_sup_left (pmem r v h)
    · have hi : i.val = n := by omega
      simp only [hi]; exact Submodule.mem_sup_right (mem_span_singleton_self _)
  · exact sup_le (pre_mono _ _ (by omega)) (by simpa using pmem r v (i := n) (n := n+1) (by omega))

private def stable (g : V ≃ₗ[F] V) (L : Submodule F V) := ∀ x ∈ L, g x ∈ L

private theorem stable_eq {g : V ≃ₗ[F] V} {L : Submodule F V} (h : stable g L) :
    L.map g.toLinearMap = L :=
  Submodule.eq_of_le_of_finrank_eq (map_le_iff_le_comap.mpr h) (LinearEquiv.finrank_map_eq ..)

private def stabilizer (L : Submodule F V) : Subgroup (V ≃ₗ[F] V) where
  carrier := {g | stable g L}
  one_mem' := fun _ h => h
  mul_mem' := fun hf hg x hx => hf _ (hg x hx)
  inv_mem' := by
    intro g hg x hx
    obtain ⟨y,hy,e⟩ := (stable_eq hg).ge hx
    exact (show g⁻¹ x = y by simpa using congrArg g.symm e.symm) ▸ hy

private theorem add_act (r : V ≃ₗ[F] V) (i j : ℤ) (v : V) : (r^(i+j)) v = (r^i) ((r^j) v) := by
  rw [zpow_add]; rfl

private theorem ostable (r : V ≃ₗ[F] V) (v : V) : stable r (orb r v) := by
  change orb r v ≤ (orb r v).comap r.toLinearMap
  apply map_le_iff_le_comap.mp
  rw [orb, Submodule.map_span]
  apply span_le.mpr
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  simpa [orb,add_act] using omem r v (1+i)

private theorem exists_pre (r : V ≃ₗ[F] V) (v : V) : ∃ n, pre r v n = orb r v := by
  classical
  let q (j : ℕ) := ∃ n, finrank F (pre r v n) = j
  obtain ⟨n,hn⟩ := Nat.findGreatest_spec (P := q) (n := finrank F V) (m := finrank F (pre r v 1))
    (Submodule.finrank_le _) ⟨1,rfl⟩
  have hh : pre r v n = pre r v (n+1) := by
    apply Submodule.eq_of_le_of_finrank_le (pre_mono _ _ (by omega))
    rw [hn]; exact Nat.le_findGreatest (Submodule.finrank_le _) ⟨n+1,rfl⟩
  have hg : r ∈ stabilizer (pre r v n) := by
    change pre r v n ≤ (pre r v n).comap r.toLinearMap
    apply map_le_iff_le_comap.mp
    rw [pre, Submodule.map_span]; apply span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    change r ((r ^ (i.val : ℤ)) v) ∈ pre r v n
    rw [hh]
    simpa only [Nat.cast_add,Nat.cast_one,add_act,zpow_one] using pmem r v (i := 1+i.val) (n := n+1) (by omega)
  refine ⟨n, le_antisymm (pre_le ..) (span_le.mpr (Set.range_subset_iff.mpr ?_))⟩
  intro i
  apply (show stable (r^i) _ from (stabilizer _).zpow_mem hg i) v
  rw [hh]; simpa using pmem r v (i := 0) (n := n+1) (by omega)
private def isometries (b : LinearMap.BilinForm F V) : Subgroup (V ≃ₗ[F] V) where
  carrier := {g | ∀ x y, b (g x) (g y) = b x y}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {f g} hf hg x y => (hf (g x) (g y)).trans (hg x y)
  inv_mem' := by
    intro g h x y
    simpa using (h (g.symm x) (g.symm y)).symm

private structure Action (b : LinearMap.BilinForm F V) where
  r : V ≃ₗ[F] V
  s : V ≃ₗ[F] V
  sq : s * s = 1
  rev : SemiconjBy s r r⁻¹
  hr : r ∈ isometries b
  hs : s ∈ isometries b

namespace Action

variable {b : LinearMap.BilinForm F V} (A : Action b)

private def ref (k : ℤ) := A.r^k * A.s

private theorem ref_iso (k : ℤ) : A.ref k ∈ isometries b :=
  (isometries b).mul_mem ((isometries b).zpow_mem A.hr _) A.hs

private theorem refl_move (k i : ℤ) : A.ref k * A.r^i = A.r^(-i) * A.ref k := by
  have h := A.rev.zpow_right i
  change A.s * A.r^i = (A.r⁻¹)^i * A.s at h
  rw [inv_zpow, ← zpow_neg] at h
  unfold ref
  rw [mul_assoc, h, ← mul_assoc, ← zpow_add, ← mul_assoc, ← zpow_add, add_comm]

private theorem ref_sq (k : ℤ) : A.ref k * A.ref k = 1 := by
  calc
    A.ref k * A.ref k = (A.ref k * A.r^k) * A.s := (mul_assoc ..).symm
    _ = (A.r^(-k) * (A.r^k * A.s)) * A.s := by rw [A.refl_move]; rfl
    _ = 1 := by rw [← mul_assoc, ← zpow_add]; simp [A.sq]

private theorem ref_twice (k : ℤ) (x : V) : A.ref k (A.ref k x) = x :=
  DFunLike.congr_fun (A.ref_sq k) x

private def eigen (v : V) := ∃ (k : ℤ) (a : F), a*a = 1 ∧ A.ref k v = a • v

private theorem move_eigen {v : V} {k : ℤ} {a : F} (e : A.ref k v = a • v) (i : ℤ) :
    A.ref k ((A.r^i) v) = a • (A.r^(-i)) v := by
  change (A.ref k * A.r^i) v = _
  rw [A.refl_move]; change (A.r^(-i)) (A.ref k v) = _; rw [e, map_smul]

private theorem iso_orbit (hF : (2 : F) ≠ 0) (alt : b.IsAlt) {v : V} (he : A.eigen v) :
    ∀ x ∈ orb A.r v, ∀ y ∈ orb A.r v, b x y = 0 := by
  obtain ⟨k,a,ha,e⟩ := he
  have hshift (i j t : ℤ) : b ((A.r^(i+t)) v) ((A.r^(j+t)) v) = b ((A.r^i) v) ((A.r^j) v) := by
    simpa only [add_comm i t, add_comm j t, add_act] using
      (show ∀ x y, b ((A.r^t) x) ((A.r^t) y) = b x y from (isometries b).zpow_mem A.hr t) ((A.r^i) v) ((A.r^j) v)
  have van (i j : ℤ) : b ((A.r^i) v) ((A.r^j) v) = 0 := by
    have h := (show ∀ x y, b (A.ref k x) (A.ref k y) = b x y from A.ref_iso k) ((A.r^i) v) ((A.r^j) v)
    rw [A.move_eigen e, A.move_eigen e] at h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ha, one_mul] at h
    have h' := hshift (-i) (-j) (i+j)
    rw [show -i+(i+j)=j by omega, show -j+(i+j)=i by omega, h] at h'
    have nn := alt.neg_eq ((A.r^i) v) ((A.r^j) v)
    rw [h'] at nn
    exact (mul_eq_zero.mp (show 2*b ((A.r^i) v) ((A.r^j) v) = 0 by linear_combination -nn)).resolve_left hF
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨j,rfl⟩ := hy; exact van i j
    | zero => simp
    | add _ _ _ _ h j => simp [map_add,h,j]
    | smul _ _ _ h => simp [map_smul,h]
  | zero => simp
  | add _ _ _ _ h j => simp [map_add,h,j]
  | smul _ _ _ h => simp [map_smul,h]

private theorem eigen_stable {v : V} (h : A.eigen v) : stable A.s (orb A.r v) := by
  obtain ⟨k,a,_,e⟩ := h
  have hh : stable (A.ref k) (orb A.r v) := by
    change orb A.r v ≤ (orb A.r v).comap (A.ref k).toLinearMap
    apply span_le.mpr ∘ Set.range_subset_iff.mpr
    intro i
    change A.ref k ((A.r ^ i) v) ∈ orb A.r v
    rw [A.move_eigen e]; exact (orb A.r v).smul_mem a (omem A.r v (-i))
  have rr : A.r ∈ stabilizer (orb A.r v) := ostable A.r v
  have h' := (stabilizer (orb A.r v)).mul_mem ((stabilizer _).zpow_mem rr (-k)) (show A.ref k ∈ stabilizer _ from hh)
  change A.s ∈ stabilizer (orb A.r v)
  simpa [ref, ← mul_assoc, ← zpow_add] using h'
private theorem project (hF : (2 : F) ≠ 0) (k : ℤ) (x : V) (f : V →ₗ[F] F) (hf : f x ≠ 0) :
    ∃ w, A.eigen w ∧ f w ≠ 0 ∧ (w = x + A.ref k x ∨ w = x - A.ref k x) := by
  by_cases hp : f (x + A.ref k x) = 0
  · refine ⟨x - A.ref k x, ⟨k,-1,by simp,by simp [map_sub,A.ref_twice]⟩, ?_, Or.inr rfl⟩
    intro hm
    rw [map_add] at hp
    rw [map_sub] at hm
    exact (mul_ne_zero hF hf) (by linear_combination hp + hm)
  · exact ⟨x + A.ref k x, ⟨k,1,by simp,by simp [map_add,A.ref_twice,add_comm]⟩, hp, Or.inl rfl⟩

private theorem last_pre {v : V} (hv : v ≠ 0) : ∃ d : ℕ,
    pre A.r v (d+1) = orb A.r v ∧ (A.r^(d : ℤ)) v ∉ pre A.r v d := by
  classical
  have h := exists_pre A.r v
  obtain ⟨d,hd⟩ : ∃ d, Nat.find h = d+1 := by
    cases eq : Nat.find h with
    | zero =>
      have e := Nat.find_spec h; rw [eq] at e
      have hm : v ∈ pre A.r v 0 := e ▸ (by simpa using omem A.r v 0)
      exact False.elim (hv (by simpa [pre, Set.range_eq_empty] using hm))
    | succ d => exact ⟨d,rfl⟩
  have e := Nat.find_spec h
  rw [hd] at e
  refine ⟨d,e,fun hm => ?_⟩
  have : pre A.r v (d+1) = pre A.r v d := by rw [succ_pre, sup_eq_left, span_singleton_le_iff_mem]; exact hm
  have mn := Nat.find_min' h (this.symm.trans e); omega

private theorem reflect_pre {v : V} {k : ℤ} {a : F} (ev : A.ref k v = a • v) (d : ℕ) :
    stable (A.ref ((d : ℤ)-1+k)) (pre A.r v d) := by
  let t := (d : ℤ)-1
  have h (i : ℤ) : A.ref (t+k) ((A.r^i) v) = a • (A.r^(t-i)) v := by
    have E : A.ref (t+k) = A.r^t * A.ref k := by simp only [ref,zpow_add,mul_assoc]
    rw [E]; change (A.r^t) (A.ref k ((A.r^i) v)) = _
    rw [A.move_eigen ev, map_smul, ← add_act, sub_eq_add_neg]
  change pre A.r v d ≤ (pre A.r v d).comap _
  apply span_le.mpr ∘ Set.range_subset_iff.mpr
  intro i
  change A.ref (t+k) ((A.r^(i.val : ℤ)) v) ∈ pre A.r v d
  rw [h]; apply smul_mem
  have e : t - i.val = ((d-1-i.val : ℕ) : ℤ) := by dsimp [t]; omega
  rw [e]; exact pmem _ _ (by omega)

private theorem partner {v : V} (hF : (2 : F) ≠ 0) (nd : b.Nondegenerate)
    (he : A.eigen v) (d : ℕ) (hd : (A.r^(d : ℤ)) v ∉ pre A.r v d) :
    ∃ w, A.eigen w ∧ b w ((A.r^(d : ℤ)) v) ≠ 0 ∧ ∀ x ∈ pre A.r v d, b w x = 0 := by
  classical
  obtain ⟨k,a,_,ev⟩ := he
  obtain ⟨f,hf,hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hd inferInstance
  let x := (b.toDual nd).symm f
  have eval (y : V) : b x y = f y := LinearMap.BilinForm.apply_toDual_symm_apply ..
  have van : ∀ y ∈ pre A.r v d, b x y = 0 := by
    intro y hy; rw [eval]
    exact (Submodule.mem_bot F).1 (hp ▸ (Submodule.mem_map_of_mem hy : f y ∈ (pre A.r v d).map f))
  let j := (d : ℤ)-1+k
  let z := (A.r^(d : ℤ)) v
  obtain ⟨w,hw,hn,how⟩ := A.project hF j x (b.flip z) (by change b x z ≠ 0; rwa [eval])
  refine ⟨w, hw, hn, ?_⟩
  intro y hy
  have vy : b (A.ref j x) y = 0 := by
    have g := (show ∀ u t, b (A.ref j u) (A.ref j t) = b u t from A.ref_iso j) x (A.ref j y)
    rw [A.ref_twice] at g
    exact g.trans (van _ (A.reflect_pre ev d y hy))
  rcases how with rfl|rfl <;> simp [van y hy,vy]

private theorem shift_pre (v : V) (m j : ℕ) {y : V} (hy : y ∈ pre A.r v j) :
    (A.r^(m : ℤ)) y ∈ pre A.r v (j+m) := by
  suffices hh : pre A.r v j ≤ (pre A.r v (j+m)).comap (A.r^(m : ℤ)).toLinearMap from hh hy
  apply span_le.mpr ∘ Set.range_subset_iff.mpr
  intro i
  change (A.r^(m : ℤ)) ((A.r^(i.val : ℤ)) v) ∈ pre A.r v (j+m)
  rw [← add_act, ← Nat.cast_add]; exact pmem _ _ (by omega)

private theorem detects (v w : V) (d : ℕ) (h : b w ((A.r^(d : ℤ)) v) ≠ 0)
    (van : ∀ y ∈ pre A.r v d, b w y = 0) (x : V) (hx : x ∈ pre A.r v (d+1))
    (hxw : ∀ z ∈ orb A.r w, b z x = 0) : x = 0 := by
  suffices H : ∀ n ≤ d+1, ∀ y ∈ pre A.r v n, (∀ z ∈ orb A.r w, b z y = 0) → y = 0 from H _ le_rfl x hx hxw
  intro n; induction n with
  | zero => intro _ y hy _; simpa [pre,Set.range_eq_empty] using hy
  | succ j ih =>
    intro hj y hy hor
    rw [succ_pre] at hy
    obtain ⟨u,hu,t,ht,rfl⟩ := mem_sup.mp hy
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp ht
    let m := d-j
    have hm : j+m = d := by dsimp [m]; omega
    have g := (show ∀ x y, b ((A.r^(m : ℤ)) x) ((A.r^(m : ℤ)) y) = b x y from (isometries b).zpow_mem A.hr _) ((A.r^(-(m : ℤ))) w) (u + c • (A.r^(j : ℤ)) v)
    rw [hor _ (omem A.r w (-(m : ℤ))), ← add_act, add_neg_cancel, zpow_zero] at g
    change b w ((A.r^(m : ℤ)) (u+c • (A.r^(j : ℤ)) v)) = 0 at g
    have vu := van _ (hm ▸ A.shift_pre v m j hu)
    rw [map_add, map_smul, map_add, vu, zero_add, map_smul, smul_eq_mul, ← add_act, ← Nat.cast_add, Nat.add_comm m j, hm] at g
    have hc := (mul_eq_zero.mp g).resolve_right h
    subst c; simp only [zero_smul,add_zero] at *
    exact ih (by omega) _ hu hor
private def Good (L : Submodule F V) :=
  (∀ x ∈ L, ∀ y ∈ L, b x y = 0) ∧ stable A.r L ∧ stable A.s L

private theorem block (hF : (2 : F) ≠ 0) (alt : b.IsAlt) (nd : b.Nondegenerate)
    (nt : 0 < finrank F V) : ∃ U W : Submodule F V, A.Good U ∧ A.Good W ∧
    finrank F U = finrank F W ∧ Disjoint U W ∧ 0 < finrank F U ∧
    IsCompl (U ⊔ W) (b.orthogonal (U ⊔ W)) := by
  classical
  obtain ⟨x,hx⟩ := finrank_pos_iff_exists_ne_zero.mp nt
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero F hx
  obtain ⟨u,hu,hn,_⟩ := A.project hF 0 x f hf
  have nu : u ≠ 0 := fun e => hn (by simp [e])
  let q (j : ℕ) := ∃ v, A.eigen v ∧ v ≠ 0 ∧ finrank F (orb A.r v) = j
  obtain ⟨v,ev,nv,dimv⟩ := Nat.findGreatest_spec (P := q) (n := finrank F V) (m := finrank F (orb A.r u))
    (Submodule.finrank_le _) ⟨u,hu,nu,rfl⟩
  obtain ⟨d,hpre,hd⟩ := A.last_pre nv
  obtain ⟨w,ew,hw,van⟩ := A.partner hF nd ev d hd
  have nw : w ≠ 0 := fun e => hw (by simp [e])
  let U := orb A.r v
  let W := orb A.r w
  have ule : finrank F W ≤ finrank F U := dimv ▸ Nat.le_findGreatest (P := q) (Submodule.finrank_le W) ⟨w,ew,nw,rfl⟩
  have ui := A.iso_orbit hF alt ev
  have wi := A.iso_orbit hF alt ew
  have detect (x : V) (hx : x ∈ U) (h : ∀ z ∈ W, b z x = 0) : x = 0 := A.detects v w d hw van x (hpre.symm ▸ hx) h
  let l : U →ₗ[F] Module.Dual F W := b.domRestrict₁₂ U W
  have inject : Function.Injective l := (injective_iff_map_eq_zero l).2 (by
    intro x h; apply Subtype.ext
    exact detect x x.2 (fun z hz => alt.isRefl _ _ (DFunLike.congr_fun h ⟨z,hz⟩)))
  have eq : finrank F U = finrank F W := le_antisymm (by simpa only [Subspace.dual_finrank_eq] using l.finrank_le_finrank_of_injective inject) ule
  have surj : Function.Surjective l := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa only [Subspace.dual_finrank_eq] using eq)).1 inject
  have detw (z : V) (hz : z ∈ W) (h : ∀ x ∈ U, b x z = 0) : z = 0 := by
    by_contra ne
    have ne' : (⟨z,hz⟩ : W) ≠ 0 := fun e => ne (congrArg Subtype.val e)
    obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero F ne'
    obtain ⟨x,rfl⟩ := surj g
    exact hg (h x x.2)
  have dj : Disjoint U W := disjoint_def.mpr fun z hu hw => detect z hu (fun t ht => wi t ht z hw)
  have goodU : A.Good U := ⟨ui,ostable A.r v,A.eigen_stable ev⟩
  have goodW : A.Good W := ⟨wi,ostable A.r w,A.eigen_stable ew⟩
  have pos : 0 < finrank F U := finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v,by simpa using omem A.r v 0⟩, fun e => nv (congrArg Subtype.val e)⟩
  refine ⟨U,W,goodU,goodW,eq,dj,pos,(b.isCompl_orthogonal_iff_disjoint alt.isRefl).2 ?_⟩
  apply disjoint_def.mpr
  intro x hx ho
  obtain ⟨u,hu,w,hw,rfl⟩ := mem_sup.mp hx
  have hdu : u = 0 := detect u hu (fun z hz => by
    have h := ho z (Submodule.mem_sup_right hz)
    change b z (u+w) = 0 at h
    simpa [map_add,wi z hz w hw] using h)
  subst u; simp only [zero_add] at *
  exact detw w hw (fun z hz => ho z (Submodule.mem_sup_left hz))
private theorem stable_sup {g : V ≃ₗ[F] V} {U W : Submodule F V} (u : stable g U) (w : stable g W) : stable g (U ⊔ W) := by
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp hx
  exact map_add g y z ▸ mem_sup.mpr ⟨g y,u y hy,g z,w z hz,rfl⟩

private theorem stable_orth {g : V ≃ₗ[F] V} {H : Submodule F V} (hg : g ∈ isometries b)
    (hh : stable g H) : stable g (b.orthogonal H) := by
  intro x hx y hy
  obtain ⟨z,hz,eq⟩ := (stable_eq hh).ge hy
  subst y
  exact (show ∀ u v, b (g u) (g v) = b u v from hg) z x |>.trans (hx z hz)

private def restrict (P : Submodule F V) (hr : stable A.r P) (hs : stable A.s P) : Action (b.restrict P) where
  r := A.r.ofSubmodules P P (stable_eq hr)
  s := A.s.ofSubmodules P P (stable_eq hs)
  sq := by ext x; exact DFunLike.congr_fun A.sq (x : V)
  rev := by
    change _ * _ = _ * _
    ext x
    apply A.r.injective
    change A.r (A.s (A.r (x : V))) = _
    have eq := DFunLike.congr_fun A.rev.eq (x : V)
    change A.s (A.r (x : V)) = A.r.symm (A.s x) at eq
    rw [eq,A.r.apply_symm_apply]
    let R := A.r.ofSubmodules P P (stable_eq hr)
    let S := A.s.ofSubmodules P P (stable_eq hs)
    exact (congrArg Subtype.val (R.apply_symm_apply (S x))).symm
  hr := fun x y => (show ∀ x y, b (A.r x) (A.r y) = b x y from A.hr) x y
  hs := fun x y => (show ∀ x y, b (A.s x) (A.s y) = b x y from A.hs) x y

private theorem good_sup {U W : Submodule F V} (alt : b.IsAlt) (u : A.Good U) (w : A.Good W)
    (h : W ≤ b.orthogonal U) : A.Good (U ⊔ W) := by
  refine ⟨?_, stable_sup u.2.1 w.2.1, stable_sup u.2.2 w.2.2⟩
  intro x hx y hy
  obtain ⟨a,ha,c,hc,rfl⟩ := mem_sup.mp hx
  obtain ⟨d,hd,e,he,rfl⟩ := mem_sup.mp hy
  simp [map_add, u.1 a ha d hd, w.1 c hc e he, h he a ha, alt.isRefl _ _ (h hc d hd)]

private theorem good_map {P : Submodule F V} {hr : stable A.r P} {hs : stable A.s P} {L : Submodule F P}
    (h : (A.restrict P hr hs).Good L) : A.Good (L.map P.subtype) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩; exact h.1 x hx y hy
  · rintro _ ⟨x,hx,rfl⟩; exact ⟨(A.restrict P hr hs).r x,h.2.1 x hx,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩; exact ⟨(A.restrict P hr hs).s x,h.2.2 x hx,rfl⟩

private theorem decompose {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {b : LinearMap.BilinForm F V} (A : Action b) (hF : (2 : F) ≠ 0) (alt : b.IsAlt) (nd : b.Nondegenerate) :
    ∃ U W : Submodule F V, A.Good U ∧ A.Good W ∧ U ⊔ W = ⊤ := by
  classical
  by_cases nt : 0 < finrank F V
  · obtain ⟨U,W,hu,hw,_,_,pos,hc⟩ := A.block hF alt nd nt
    let P := b.orthogonal (U ⊔ W)
    have hr : stable A.r P := stable_orth A.hr (stable_sup hu.2.1 hw.2.1)
    have hs : stable A.s P := stable_orth A.hs (stable_sup hu.2.2 hw.2.2)
    have nd' : (b.restrict P).Nondegenerate := (b.restrict_nondegenerate_iff_isCompl_orthogonal alt.isRefl).2 (by
      change IsCompl (b.orthogonal (U ⊔ W)) (b.orthogonal (b.orthogonal (U ⊔ W)))
      rw [b.orthogonal_orthogonal nd alt.isRefl]; exact hc.symm)
    have decrease : finrank F P < finrank F V := by
      have hh := Submodule.finrank_add_eq_of_isCompl hc
      have hu := Submodule.finrank_mono (le_sup_left : U ≤ U ⊔ W)
      change finrank F ↥(U ⊔ W : Submodule F V) + finrank F P = _ at hh
      omega
    obtain ⟨L,M,hl,hm,h⟩ := decompose (A.restrict P hr hs) hF (fun x => alt x) nd'
    have inP (Q : Submodule F P) : Q.map P.subtype ≤ P := by rintro _ ⟨x,_,rfl⟩; exact x.2
    refine ⟨U ⊔ L.map P.subtype, W ⊔ M.map P.subtype,
      A.good_sup alt hu (A.good_map hl) ((inP L).trans (b.orthogonal_le le_sup_left)),
      A.good_sup alt hw (A.good_map hm) ((inP M).trans (b.orthogonal_le le_sup_right)), ?_⟩
    calc
      _ = (U ⊔ W) ⊔ (L ⊔ M).map P.subtype := by rw [Submodule.map_sup]; ac_rfl
      _ = ⊤ := by simpa only [h, Submodule.map_top, Submodule.range_subtype] using hc.sup_eq_top
  · have e : (⊥ : Submodule F V) = ⊤ := Submodule.eq_of_le_of_finrank_le bot_le (by simp; omega)
    have g : A.Good (⊥ : Submodule F V) := by
      refine ⟨?_,?_,?_⟩ <;> simp [stable]
    exact ⟨⊥,⊥,g,g,by simpa using e⟩
termination_by finrank F V

end Action
end OMA.S_mo_264481
open Submodule Module LinearMap OMA.S_mo_264481 in
theorem OMA.solution : type_of% @OMA.S_mo_264481.main := by
  intro F _ hF V _ _ _ n _ hdim b alt nd s t hs ht hbs hbt
  have sq : s*s = 1 := by simpa only [pow_two] using hs
  have tq : t*t = 1 := by simpa only [pow_two] using ht
  have si : s⁻¹ = s := inv_eq_of_mul_eq_one_right sq
  have ti : t⁻¹ = t := inv_eq_of_mul_eq_one_right tq
  let A : OMA.S_mo_264481.Action b := {
    r := s*t, s := s, sq := sq
    rev := by change s*(s*t) = (s*t)⁻¹*s; rw [mul_inv_rev,si,ti,←mul_assoc,sq,one_mul,mul_assoc,sq,mul_one]
    hr := (isometries b).mul_mem hbs hbt
    hs := hbs }
  have ha : b.IsAlt := alt
  have hb : b.Nondegenerate := ⟨nd,fun y h => nd y fun x => ha.isRefl _ _ (h x)⟩
  obtain ⟨U,W,hu,hw,top⟩ := A.decompose hF ha hb
  have dis : Disjoint U W := Submodule.disjoint_def.mpr (by
    intro x hx hy; apply nd x; intro y
    obtain ⟨u,uu,w,ww,rfl⟩ := Submodule.mem_sup.mp (show y ∈ U ⊔ W from top ▸ Submodule.mem_top)
    simp [map_add,hu.1 x hx u uu,hw.1 x hy w ww])
  have comp : IsCompl U W := IsCompl.of_eq dis.eq_bot top
  have bound (L : Submodule F V) (g : A.Good L) : finrank F L ≤ n := by
    have le : L ≤ LinearMap.BilinForm.orthogonal b L := fun y hy x hx => g.1 x hx y hy
    have h := Submodule.finrank_mono le
    rw [LinearMap.BilinForm.finrank_orthogonal hb,hdim] at h
    omega
  have dim := Submodule.finrank_add_eq_of_isCompl comp
  have bu := bound U hu
  have bw := bound W hw
  have invariants (L : Submodule F V) (h : A.Good L) (eq : finrank F L = n) :
      finrank F L = n ∧ (∀ x ∈ L, ∀ y ∈ L, b x y = 0) ∧
      L.map s.toLinearMap = L ∧ L.map t.toLinearMap = L := by
    refine ⟨eq,h.1,stable_eq h.2.2,stable_eq ?_⟩
    have e : s*(s*t) = t := by rw [←mul_assoc,sq,one_mul]
    intro x hx
    exact e ▸ (show (s*(s*t)) x ∈ L from h.2.2 _ (h.2.1 x hx))
  exact ⟨U,W,comp,fun L e => e.elim (fun u => u ▸ invariants U hu (by omega)) (fun w => w ▸ invariants W hw (by omega))⟩
