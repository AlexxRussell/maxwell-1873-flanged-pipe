module

public import PipeProofs.Maxwell.TraceSpan
public import PipeProofs.Maxwell.Projection
public import PipeProofs.Maxwell.Moments

@[expose] public section

/-! All modes and their energies are fixed before solving for the field.
The formula is an absolutely convergent series for each positive conductivity. -/
noncomputable section
open scoped RealInnerProductSpace
namespace Maxwell

theorem Proof.exists_unique_field (s : ℝ) : ∃! U, IsWeakField s U := by
  obtain ⟨U,hm,hU⟩ := by_graph (trial s) mouth (Ray.finite_estimate s)
  exact ⟨U,⟨hm,hU⟩,fun _ h => field_unique h ⟨hm,hU⟩⟩

theorem Proof.convergent_formula {s : ℝ} (hs : 0 < s) :
    (∀ k, 0 ≤ increment (energy s) mouth k) ∧
    HasSum (increment (energy s) mouth) (correction s) ∧
    (∃! U, IsWeakField s U ∧ correction s = ‖U‖^2) := by
  obtain ⟨U,hU,hu⟩ := Proof.exists_unique_field s
  refine ⟨increment_nonneg hs hU,?_,U,⟨hU,correction_eq hs hU⟩,fun _ h => hu _ h.1⟩
  rw [correction_eq hs hU]
  exact series_for_weak_field hs hU

end Maxwell
