import Mathlib

/-!
# Is it possible to decrease the rank of known structures?

Source: https://mathoverflow.net/questions/37621
Credit: @Aryan-Poonacha
I formalize the question about the integer ring. The source also asks
about other number systems. I use Stefan Geschke's finite-rank coding
argument from answer 37631. In both encodings the ordered pairs are
Kuratowski pairs, and the ring record is (carrier,(addition,multiplication)).
Injective labels identify ℤ bijectively with the carrier. The two graphs
in that record explicitly transport both operations under this bijection.
-/
namespace OMA.S_mo_37621

noncomputable def natSet (n : ℕ) : ZFSet.{0} := (n : Ordinal.{0}).toZFSet

noncomputable def usual (z : ℤ) : ZFSet.{0} :=
  ZFSet.range fun p : {p : ℕ × ℕ // (p.1:ℤ) - p.2 = z} =>
    ZFSet.pair (natSet p.val.1) (natSet p.val.2)

noncomputable def graph (e : ℤ → ZFSet.{0}) (f : ℤ → ℤ → ℤ) : ZFSet.{0} :=
  ZFSet.range fun p : ℤ × ℤ => ZFSet.pair (ZFSet.pair (e p.1) (e p.2)) (e (f p.1 p.2))

noncomputable def record (e : ℤ → ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.pair (ZFSet.range e) (ZFSet.pair (graph e (·+·)) (graph e (·*·)))

theorem main : Function.Injective usual ∧ ∃ e : ℤ → ZFSet.{0},
    Function.Injective e ∧ (record e).rank < (record usual).rank := by
  sorry

end OMA.S_mo_37621
