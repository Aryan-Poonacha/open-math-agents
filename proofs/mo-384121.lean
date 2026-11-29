import OMAStatements.S_mo_384121
open OMA.S_mo_384121
namespace QuarticPoints

theorem quadratic_finite (a b c : K) (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Set.Finite {s : K | a*s^2+b*s+c = 0} := by
  let p : Polynomial K := Polynomial.C a * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have ev (s : K) : p.eval s = a*s^2+b*s+c := by simp [p]
  have hp : p ≠ 0 := by
    intro h
    have h0 := ev 0
    have h1 := ev 1
    have h2 := ev (-1)
    rw [h] at h0 h1 h2
    norm_num at h0 h1 h2
    rcases hn with h|h|h
    · exact h (by linear_combination -(h1+h2)/2 + h0)
    · exact h (by linear_combination -(h1-h2)/2)
    · exact h (by linear_combination -h0)
  exact (Polynomial.finite_setOfPred_isRoot hp).subset fun x hx => (ev x).trans hx

def cubicPairs : Set (K × K) := {p | p.2^2 = p.1^3+1}
theorem cubic_infinite (h : Nonempty (EC.Point ≃+ (ZMod 6 × ℤ))) : cubicPairs.Infinite := by
  classical
  let enc : EC.Point → Option cubicPairs := fun
    | .zero => none
    | .some x y hy => some ⟨(x,y+x+1), by
        have he := (EC.equation_iff x y).mp hy.1
        change y^2+2*x*y+2*y = x^3+(-1)*x^2+(-2)*x+0 at he
        change (y+x+1)^2 = x^3+1
        linear_combination he⟩
  have inj : Function.Injective enc := by
    intro p q eq
    cases p <;> cases q <;> simp [enc] at eq ⊢ <;> grind
  intro hf
  haveI := hf.to_subtype
  haveI : Finite EC.Point := Finite.of_injective enc inj
  haveI : Infinite EC.Point := Infinite.of_injective h.some.symm h.some.symm.injective
  exact not_finite EC.Point

noncomputable def D (s : K) := (s+1)^2+3
noncomputable def U (p : K × K) := (p.2-3)/D p.1
def good : Set (K × K) := {p | p ∈ cubicPairs ∧ D p.1 ≠ 0}
theorem good_inf (h : cubicPairs.Infinite) : good.Infinite := by
  have hD : Set.Finite {s : K | D s = 0} :=
    (quadratic_finite 1 2 4 (Or.inl one_ne_zero)).subset fun x hx => by
      change D x = 0 at hx
      unfold D at hx
      change 1*x^2+2*x+4 = 0
      linear_combination hx
  have ht (s : K) : Set.Finite {t : K | t^2 = s^3+1} :=
    (quadratic_finite 1 0 (-(s^3+1)) (Or.inl one_ne_zero)).subset fun t ht => by
      change 1*t^2+0*t+ -(s^3+1) = 0
      change t^2 = s^3+1 at ht
      linear_combination ht
  let bad := ⋃ s ∈ {s : K | D s = 0}, (Prod.mk s) '' {t : K | t^2 = s^3+1}
  have hb : bad.Finite := hD.biUnion fun s _ => (ht s).image _
  apply (h.sdiff hb).mono
  rintro ⟨s,t⟩ ⟨hc,hn⟩
  refine ⟨hc, fun hz => hn ?_⟩
  exact Set.mem_iUnion₂.mpr ⟨s,hz,t,hc,rfl⟩

theorem rel {p : K × K} (hp : p ∈ good) :
    D p.1*(U p)^2+6*U p+2-p.1 = 0 := by
  rcases p with ⟨s,t⟩
  obtain ⟨hc,hd⟩ := hp
  change t^2 = s^3+1 at hc
  change D s * ((t-3)/D s)^2 + 6*((t-3)/D s)+2-s=0
  field_simp [hd]
  unfold D
  linear_combination hc

def fiber (u : K) : Set K := {s | D s*u^2+6*u+2-s=0}
theorem finite_fiber (u : K) : (fiber u).Finite := by
  have hn : u^2 ≠ 0 ∨ 2*u^2-1 ≠ 0 ∨ 4*u^2+6*u+2 ≠ 0 := by
    by_cases hu : u = 0
    · subst u; norm_num
    · exact Or.inl (pow_ne_zero _ hu)
  apply (quadratic_finite _ _ _ hn).subset
  intro s hs
  change ((s+1)^2+3)*u^2+6*u+2-s=0 at hs
  change u^2*s^2+(2*u^2-1)*s+(4*u^2+6*u+2)=0
  linear_combination hs

theorem infinite_params (h : good.Infinite) : (U '' good).Infinite := by
  intro hf
  let pts (u : K) : Set (K × K) := (fun s : K => (s,D s*u+3)) '' fiber u
  have hb : (⋃ u ∈ U '' good, pts u).Finite := hf.biUnion fun u _ => (finite_fiber u).image _
  apply h (hb.subset ?_)
  rintro ⟨s,t⟩ hp
  let u := U (s,t)
  have hu : u ∈ U '' good := ⟨(s,t),hp,rfl⟩
  apply Set.mem_iUnion₂.mpr
  refine ⟨u,hu,?_⟩
  change (s,t) ∈ (fun v : K => (v,D v*u+3)) '' fiber u
  refine ⟨s,?_,?_⟩
  · exact rel (p := (s,t)) hp
  · suffices he : D s*((t-3)/D s)+3=t by exact Prod.ext rfl he
    have hd : D s ≠ 0 := hp.2
    field_simp [hd]
    <;> ring

noncomputable def A (u : K) := 6*u*(u+1)+2
noncomputable def B (u : K) := (2*u+1)*(6*u*(u+1)+1)
theorem point_exists (u : K) (hu : u ∈ U '' good) (ha : A u ≠ 0) :
    ∃ z, quartic (u+1) u z = 0 := by
  obtain ⟨⟨s,t⟩,hp,rfl⟩ := hu
  generalize he : U (s,t) = u at *
  have hr := rel hp
  rw [he] at hr
  change ((s+1)^2+3)*u^2+6*u+2-s=0 at hr
  let w := 2*(s+1)*u^2-1
  have hw : w^2 = 1-12*(u*(u+1))^2 := by
    dsimp [w]
    linear_combination 4*u^2*hr
  have hb : B u^2-4*(u*(u+1))*(A u)^2 = 1-12*(u*(u+1))^2 := by unfold B A; ring
  let z := (w-B u)/(2*A u)
  refine ⟨z,?_⟩
  have hz : A u*z^2 + B u*z + (u*(u+1))*A u = 0 := by
    dsimp [z]
    field_simp [ha]
    linear_combination hw - hb
  change quartic (u+1) u z = 0
  convert hz using 1
  unfold quartic A B
  ring

theorem distinct_lines (u v z t : K)
    (he : Submodule.span K {![u+1,u,z]} = Submodule.span K {![v+1,v,t]}) : u = v := by
  have hm := he.le (Submodule.mem_span_singleton_self ![u+1,u,z])
  obtain ⟨c,h⟩ := Submodule.mem_span_singleton.mp hm
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  change c*(v+1)=u+1 at h0
  change c*v=u at h1
  have hc : c=1 := by linear_combination h0-h1
  simpa [hc,eq_comm] using h1

end QuarticPoints
open QuarticPoints
theorem OMA.solution : type_of% @OMA.S_mo_384121.main := by
  classical
  intro h
  have hi := infinite_params (good_inf (cubic_infinite h))
  have hf : Set.Finite {u : K | A u=0} :=
    (quadratic_finite 6 6 2 (Or.inl (by norm_num))).subset fun u hu => by
      change 6*u^2+6*u+2=0
      change 6*u*(u+1)+2=0 at hu
      linear_combination hu
  let T := (U '' good) \ {u : K | A u = 0}
  have hT : T.Infinite := hi.sdiff hf
  let z (i : T) := Classical.choose (point_exists i.val i.property.1 i.property.2)
  let L (i : T) := Submodule.span K {![i.val+1,i.val,z i]}
  haveI := hT.to_subtype
  apply Set.infinite_of_injective_forall_mem (f := L)
  · intro i j he
    exact Subtype.ext (distinct_lines _ _ _ _ he)
  · intro i
    refine ⟨i.val+1,i.val,z i,?_,Classical.choose_spec (point_exists _ i.property.1 i.property.2),rfl⟩
    by_cases hi : i.val = 0
    · simp [hi]
    · exact Or.inr (Or.inl hi)

