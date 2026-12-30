module

public import PipeProofs

@[expose] public section

noncomputable section

namespace Maxwell
open MeasureTheory Set
open scoped RealInnerProductSpace

theorem exists_unique_field (s : ℝ) : ∃! U, IsWeakField s U :=
  Proof.exists_unique_field s

theorem convergent_formula {s : ℝ} (hs : 0 < s) :
    (∀ k, 0 ≤ increment (energy s) mouth k) ∧
    HasSum (increment (energy s) mouth) (correction s) ∧
    (∃! U, IsWeakField s U ∧ correction s = ‖U‖^2) :=
  Proof.convergent_formula hs

theorem rational_increment (s : ℚ) (k : ℕ) :
    RationalEntry (increment (energy s) mouth k) :=
  Proof.rational_increment s k

end Maxwell

namespace Maxwell
open Filter MeasureTheory
open scoped Topology

theorem tendsto_bernsteinEstimate {ν : Measure unitInterval} [IsFiniteMeasure ν] {F : ℝ → ℝ}
    (hF : ∀ s : ℝ, 0 < s → F s = ∫ x : unitInterval, 1 / (1 + s * (x : ℝ)) ∂ν)
    (f : C(unitInterval, ℝ)) :
    Tendsto (bernsteinEstimate (moment F) f) atTop (𝓝 (∫ x : unitInterval, f x ∂ν)) :=
  Proof.tendsto_bernsteinEstimate hF f

theorem measure_eq_of_stieltjes {ν : Measure unitInterval} [IsFiniteMeasure ν] {F : ℝ → ℝ}
    (hF : ∀ s : ℝ, 0 < s → F s = ∫ x : unitInterval, 1 / (1 + s * (x : ℝ)) ∂ν)
    {ν' : Measure unitInterval} [IsFiniteMeasure ν']
    (hF' : ∀ s : ℝ, 0 < s → F s = ∫ x : unitInterval, 1 / (1 + s * (x : ℝ)) ∂ν') :
    ν = ν' :=
  Proof.measure_eq_of_stieltjes hF hF'

end Maxwell

#print axioms Maxwell.exists_unique_field
#print axioms Maxwell.convergent_formula
#print axioms Maxwell.rational_increment
#print axioms Maxwell.tendsto_bernsteinEstimate
#print axioms Maxwell.measure_eq_of_stieltjes
