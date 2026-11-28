import OMAReductions.R_mo_239499_R1

-- Credit: @Aryan-Poonacha

/-!
For a passing candidate N, the order of 2 modulo every prime power p^a dividing
N divides p-1, even when a>1. Euler's totient bound loses its p-primary factor
because this order also divides N-1. In particular each repeated prime must
lift the base-2 Fermat congruence to the full power occurring in N.
-/
namespace OMA.R_mo_239499_R1_H2_R1

private lemma local_conditions {N p a m : ℕ} (hodd : N % 2 = 1)
    (pass : N ∣ 2 ^ ((N-1)/2) + 1) (hp : p.Prime) (hm : m = p^(a+1)) (hd : m ∣ N) :
    (2 : ZMod m) ^ (p-1) = 1 ∧
    (2 : ZMod m) ^ (((N-1)/2) % (p-1)) = -1 := by
  let x : ZMod m := 2
  have hpn : p ∣ N := (dvd_pow_self p (Nat.succ_ne_zero a)).trans (hm ▸ hd)
  have hp2 : ¬p ∣ 2 := by
    intro hh
    rcases (Nat.dvd_prime Nat.prime_two).mp hh with hh | hh
    · exact hp.ne_one hh
    · subst p
      omega
  have hhalf : x ^ ((N-1)/2) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ m).mpr (hd.trans pass)
    push_cast at h
    change (2 : ZMod m) ^ ((N-1)/2) = -1
    linear_combination h
  have first : orderOf x ∣ N-1 := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [show N-1 = ((N-1)/2)*2 by omega, pow_mul, hhalf, neg_one_sq]
  have hpN : p.Coprime (N-1) := hp.coprime_iff_not_dvd.mpr (by
    intro hf
    have hh := Nat.dvd_sub hpn hf
    rw [show N-(N-1)=1 by omega] at hh
    exact hp.not_dvd_one hh)
  have hc : (orderOf x).Coprime (p^a) :=
    (Nat.Coprime.of_dvd_left first hpN.symm).pow_right a
  have euler := Nat.ModEq.pow_totient (hp.coprime_pow_of_not_dvd (m := a+1) hp2)
  have he : x ^ m.totient = 1 := by
    rw [← hm] at euler
    have he := (ZMod.natCast_eq_natCast_iff _ _ m).mpr euler
    push_cast at he
    exact he
  have second : orderOf x ∣ p^a * (p-1) := by
    simpa only [hm, Nat.totient_prime_pow_succ hp a] using orderOf_dvd_iff_pow_eq_one.mpr he
  have short : x ^ (p-1) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (hc.dvd_of_dvd_mul_left second)
  refine ⟨short, ?_⟩
  let E := (N-1)/2
  change x ^ (E % (p-1)) = -1
  calc
    _ = x ^ (E % (p-1) + (p-1) * (E / (p-1))) := by rw [pow_add, pow_mul, short, one_pow, mul_one]
    _ = -1 := by rw [Nat.mod_add_div]; exact hhalf

/-- Rule out the squarefree composites by finding a prime factor which fails
the short local half-exponent test. -/
def H1 : Prop := ∀ n : ℕ, n % 2 = 1 → let N := 4+n^2
  ¬17 ∣ N → Squarefree N → ¬N.Prime →
  ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ (2 : ZMod p)^(((N-1)/2)%(p-1)) ≠ -1

/-- In the repeated-prime case, it suffices to obstruct a lifted Fermat
congruence or the short local half-exponent test at a prime divisor. -/
def H2 : Prop := ∀ n : ℕ, n % 2 = 1 → let N := 4+n^2
  ¬17 ∣ N → (∃ q : ℕ, q.Prime ∧ q^2 ∣ N) →
  (∃ p a : ℕ, p.Prime ∧ p^(a+2) ∣ N ∧ (2 : ZMod (p^(a+2)))^(p-1) ≠ 1) ∨
  ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ (2 : ZMod p)^(((N-1)/2)%(p-1)) ≠ -1

theorem main : H1 → H2 → OMA.R_mo_239499_R1.H2 := by
  intro sq repeated n hn N no17 passes
  have odd : N%2 = 1 := by simp [N, Nat.add_mod, Nat.pow_mod n 2 2, hn]
  have strip (p : ℕ) (hp : p.Prime) (hd : p ∣ N) :
      (2 : ZMod p)^(((N-1)/2)%(p-1)) = -1 := (local_conditions (N := N) (a := 0) odd passes hp (by simp) hd).2
  by_contra hcomp
  by_cases sf : Squarefree N
  · obtain ⟨p,hp,hd,hbad⟩ := sq n hn no17 sf hcomp
    exact hbad (strip p hp hd)
  · rw [Nat.squarefree_iff_prime_squarefree] at sf
    push Not at sf
    obtain ⟨q,hq,hdiv⟩ := sf
    rcases repeated n hn no17 ⟨q,hq,by change q^2 ∣ N; simpa [pow_two] using hdiv⟩ with bad | bad
    · obtain ⟨p,a,hp,hd,hbad⟩ := bad
      exact hbad (local_conditions (N := N) (a := a+1) odd passes hp rfl hd).1
    · obtain ⟨p,hp,hd,hbad⟩ := bad
      exact hbad (strip p hp hd)
end OMA.R_mo_239499_R1_H2_R1
