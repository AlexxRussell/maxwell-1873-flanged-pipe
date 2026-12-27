import Maxwell.TraceSpan
import Maxwell.Projection
import Maxwell.Moments

/-! All modes and their energies are fixed before solving for the field.
The formula is an absolutely convergent series for each positive conductivity. -/
noncomputable section
open scoped RealInnerProductSpace
namespace Maxwell

theorem exists_unique_field (s : ℝ) : ∃! U, IsWeakField s U := by
  obtain ⟨U,hm,hU⟩ := by_graph (trial s) mouth (Ray.finite_estimate s)
  exact ⟨U,⟨hm,hU⟩,fun _ h => field_unique h ⟨hm,hU⟩⟩

theorem convergent_formula {s : ℝ} (hs : 0 < s) :
    (∀ k, 0 ≤ increment (energy s) mouth k) ∧
    HasSum (increment (energy s) mouth) (correction s) ∧
    (∃! U, IsWeakField s U ∧ correction s = ‖U‖^2) := by
  obtain ⟨U,hU,hu⟩ := exists_unique_field s
  refine ⟨increment_nonneg hs hU,?_,U,⟨hU,correction_eq hs hU⟩,fun _ h => hu _ h.1⟩
  rw [correction_eq hs hU]
  exact series_for_weak_field hs hU

#print axioms exists_unique_field
#print axioms convergent_formula
end Maxwell
