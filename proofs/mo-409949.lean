import OMAStatements.S_mo_409949

open OMA.S_mo_409949 Finset

namespace PositiveLength

open scoped Classical

variable {ι V D : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup D] [Module ℝ D] {P : RootPairing ι ℝ V D} (B : P.Base)

lemma cons_word (a : B.support) (l : List B.support) :
    word B (a::l) = P.reflectionPerm a * word B l := rfl

lemma snoc_word (l : List B.support) (a : B.support) :
    word B (l++[a]) = word B l * P.reflectionPerm a := by simp [word]

lemma word_add (l : List B.support) {i j k : ι} (h : P.root k = P.root i + P.root j) :
    P.root (word B l k) = P.root (word B l i) + P.root (word B l j) := by
  induction l with
  | nil => exact h
  | cons a l ih => simp only [cons_word,Equiv.Perm.mul_apply,P.root_reflectionPerm,map_add,ih]

lemma rootNeg (i : ι) :
    let := P.indexNeg
    P.root (-i) = -P.root i := by
  exact (P.root_reflectionPerm i i).trans (P.reflection_apply_self i)

lemma word_neg (l : List B.support) (i : ι) :
    let := P.indexNeg
    word B l (-i) = -(word B l i) := by
  let := P.indexNeg
  induction l with
  | nil => rfl
  | cons a l ih =>
    apply P.root.injective
    simp only [cons_word,Equiv.Perm.mul_apply,ih,P.root_reflectionPerm,rootNeg,map_neg]

lemma intertwine (l : List B.support) (j : ι) :
    P.reflectionPerm (word B l j) * word B l = word B l * P.reflectionPerm j := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    have h (i : ι) : P.reflectionPerm (P.reflectionPerm a i) * P.reflectionPerm a =
        P.reflectionPerm a * P.reflectionPerm i := by
      ext k
      apply P.root.injective
      simp only [Equiv.Perm.mul_apply,P.root_reflectionPerm,P.reflection_reflectionPerm,
        LinearEquiv.mul_apply,P.reflection_same]
    rw [cons_word,Equiv.Perm.mul_apply,← mul_assoc,h,mul_assoc,ih,mul_assoc]

lemma shortest (l : List B.support) : ∃ t, word B t = word B l ∧ Reduced B t := by
  classical
  let p := fun n => ∃ t : List B.support, word B t = word B l ∧ t.length = n
  have h : ∃ n, p n := ⟨l.length,l,rfl,rfl⟩
  obtain ⟨t,ht,hn⟩ := Nat.find_spec h
  exact ⟨t,ht,fun u hu => hn ▸ Nat.find_min' h ⟨u,hu.trans ht,rfl⟩⟩

variable [Fintype ι] [P.IsReduced] [P.IsCrystallographic]

lemma exchange (l : List B.support) (j : B.support) (h : ¬ B.IsPos (word B l j)) :
    ∃ t, word B t = word B l * P.reflectionPerm j ∧ t.length+1 = l.length := by
  induction l with
  | nil => exact (h (B.isPos_of_mem_support j.property)).elim
  | cons a l ih =>
    by_cases hp : B.IsPos (word B l j)
    · have he : word B l j = a := by
        by_contra hn
        exact h (hp.reflectionPerm a.property hn)
      refine ⟨l,?_,rfl⟩
      have hi := intertwine B l j
      rw [he] at hi
      rw [cons_word,mul_assoc,← hi,← mul_assoc,← sq,P.reflectionPerm_sq,one_mul]
    · obtain ⟨t,ht,ht'⟩ := ih hp
      refine ⟨a::t,?_,by simp [ht']⟩
      rw [cons_word,ht,cons_word,mul_assoc]

noncomputable def invCount (w : Equiv.Perm ι) : ℕ := by
  classical
  exact ∑ i, if B.IsPos i ∧ ¬ B.IsPos (w i) then 1 else 0

lemma step (l : List B.support) (a : B.support) (hp : B.IsPos (word B l a)) :
    invCount B (word B (l++[a])) = invCount B (word B l)+1 := by
  classical
  let := P.indexNeg
  let s := P.reflectionPerm a
  let w := word B l
  let c := fun i => if B.IsPos i ∧ ¬ B.IsPos (w i) then 1 else 0
  let g := fun i => if B.IsPos (s i) ∧ ¬ B.IsPos (w i) then 1 else 0
  have hs : B.IsPos a.val := B.isPos_of_mem_support a.property
  have hn := RootPairing.Base.IsPos.neg_iff_not B
  have eqn (i : ι) : g i = c i + if i = -a.val then 1 else 0 := by
    by_cases h1 : i = a.val
    · subst i
      have hne : a.val ≠ -a.val := fun h => (hn a.val).mp (h ▸ hs) hs
      simp only [g,c,w,hp,not_true_eq_false,and_false,if_false,hne,add_zero]
    by_cases h2 : i = -a.val
    · subst i
      have he : s (-a.val) = a.val := P.reflectionPerm_self a.val a.val
      have hwp : ¬B.IsPos (w (-a.val)) := by
        change ¬ B.IsPos (word B l (-a.val))
        rw [word_neg,hn]
        exact not_not_intro hp
      have ha' : ¬ B.IsPos (-a.val) := fun h => (hn a.val).mp h hs
      simp only [g,c,he,hs,hwp,ha',not_false_eq_true,and_self,if_true,if_false,false_and,zero_add]
    have hsne : s i ≠ a.val := by
      intro h
      exact h2 (show i = s a.val from (P.reflectionPerm_self a.val i).symm.trans (congrArg s h))
    have hiff : B.IsPos (s i) ↔ B.IsPos i :=
      ⟨fun h => P.reflectionPerm_self a.val i ▸ h.reflectionPerm a.property hsne,
        fun h => h.reflectionPerm a.property h1⟩
    simp only [g,c,hiff,h2,if_false,add_zero]
  have H := Equiv.sum_comp s g
  change (∑ i, g (s i)) = ∑ i, g i at H
  have lhs : invCount B (word B (l++[a])) = ∑ i, g (s i) := by
    simp only [invCount,snoc_word,g,s,P.reflectionPerm_self,Equiv.Perm.mul_apply,w]
  rw [lhs,H]
  simp only [eqn,sum_add_distrib]
  simp [c,invCount,w]

lemma reduced_count (l : List B.support) (hr : Reduced B l) :
    invCount B (word B l) = l.length := by
  classical
  induction l using List.reverseRecOn with
  | nil => simp [invCount,word]
  | append_singleton l a ih =>
    have hr' : Reduced B l := by
      intro t ht
      have hh := hr (t++[a]) (by rw [snoc_word,snoc_word,ht])
      simpa using hh
    have hp : B.IsPos (word B l a) := by
      by_contra h
      obtain ⟨t,ht,hl⟩ := exchange B l a h
      have hh := hr t (by rwa [snoc_word])
      simp at hh
      omega
    rw [step B l a hp,ih hr']
    simp

lemma finish (l : List B.support) (h : Reduced B l) (hm : ∀ t, Reduced B t → t.length ≤ l.length) :
    (Finset.univ.filter (fun i => B.IsPos i)).card = l.length := by
  classical
  let := P.indexNeg
  have negs (j : B.support) : ¬ B.IsPos (word B l j) := by
    intro hj
    obtain ⟨t,ht,hr⟩ := shortest B (l++[j])
    have hc := reduced_count B t hr
    rw [ht,step B l j hj,reduced_count B l h] at hc
    have := hm t hr
    omega
  have negall (i : ι) (hi : B.IsPos i) : B.IsPos (-(word B l i)) := by
    apply hi.induction_on_add (p := fun k => B.IsPos (-(word B l k)))
    · intro j hj
      exact (RootPairing.Base.IsPos.neg_iff_not B _).mpr (negs ⟨j,hj⟩)
    · intro i j k he hi hj
      apply hi.add ((RootPairing.Base.IsPos.neg_iff_not B _).mpr (negs ⟨j,hj⟩))
      simp only [rootNeg,word_add B l he,neg_add]
  rw [← reduced_count B l h]
  unfold invCount
  have hc (i : ι) : (B.IsPos i ∧ ¬ B.IsPos (word B l i)) ↔ B.IsPos i :=
    ⟨And.left,fun hi => ⟨hi,(RootPairing.Base.IsPos.neg_iff_not B _).mp (negall i hi)⟩⟩
  simp only [hc,Finset.card_filter]

end PositiveLength

theorem OMA.solution : type_of% @OMA.S_mo_409949.main := by
  intros
  apply PositiveLength.finish <;> assumption
