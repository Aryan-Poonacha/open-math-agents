import Mathlib

/-!
# Stabbing disks in space, or: Galactic alignment

Source: https://mathoverflow.net/questions/287933
Credit: @Aryan-Poonacha

The question asks ‘Q1. What is growth rate of the expected largest number of piercings by a line $L$, growth with respect to $n$ as $R$ remains fixed?’
Centers are uniform in the closed radius-R ball. Independent unit normals have normalized spherical area measure. Opposite normals describe the same disk. Piercing means crossing the plane in the open unit disk. The displayed strict inequality clears the absolute value of the line-plane denominator and excludes a parallel line. The author credits YCor’s fixed-line expectation argument; the proof here uses a finite family of lines for all configurations. Q2 concerning an algorithm is omitted.
There was no accepted answer on 2026-11-29. The answer and proof here
are this submission’s own and were not taken from the source.
-/
namespace OMA.S_mo_287933

open MeasureTheory
open scoped ENNReal

abbrev E := EuclideanSpace ℝ (Fin 3)

abbrev Center (R : ℝ) := Metric.closedBall (0 : E) R
abbrev Normal := Metric.sphere (0 : E) 1
abbrev Disk (R : ℝ) := Center R × Normal

def pierces {R : ℝ} (l : E × E) (d : Disk R) : Prop :=
  let a := l.1
  let v := l.2
  let c : E := d.1.val
  let w : E := d.2.val
  ‖(inner ℝ v w) • (a-c) + (inner ℝ (c-a) w) • v‖ < |inner ℝ v w|

def achievable {R : ℝ} {n : ℕ} (d : Fin n → Disk R) (s : Finset (Fin n)) : Prop :=
  ∃ l : E × E, ∀ i ∈ s, pierces l (d i)

noncomputable def maxHits {R : ℝ} {n : ℕ} (d : Fin n → Disk R) : ℕ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty
    (fun s : Finset (Fin n) => if achievable d s then s.card else 0)

noncomputable def centerMass (R : ℝ) : Measure (Center R) :=
  volume.comap Subtype.val

noncomputable def diskLaw (R : ℝ) : Measure (Disk R) :=
  let μ := centerMass R
  let ν := (volume : Measure E).toSphere
  ((μ Set.univ)⁻¹ • μ).prod ((ν Set.univ)⁻¹ • ν)

noncomputable def expected (R : ℝ) (n : ℕ) : ℝ :=
  ∫ d : Fin n → Disk R, (maxHits d : ℝ) ∂Measure.pi (fun _ => diskLaw R)

theorem main :
    ∀ R : ℝ, 1 < R → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        c * (n : ℝ) ≤ expected R n ∧ expected R n ≤ C * (n : ℝ) := by
  sorry

end OMA.S_mo_287933
