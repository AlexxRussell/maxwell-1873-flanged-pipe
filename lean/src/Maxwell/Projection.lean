import Maxwell.Cell
import Maxwell.Box
import Maxwell.Gram
import Mathlib.Tactic.FieldSimp

/-! Explicit energy series for the transmission problem in the weak formulation. -/
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Maxwell

def energy (s : ℝ) : Entry := fun i j =>
  let a := i.unpair.1
  let b := i.unpair.2
  let c := j.unpair.1
  let d := j.unpair.2
  box 0 a b c d + s * (-1:ℝ)^(b+d) * box (1/2) a b c d

/-- The correction as a series with elementary entries. -/
def correction (s : ℝ) : ℝ := answer (energy s) mouth

lemma energy_eq {s : ℝ} (hs : 0 ≤ s) (i j : ℕ) :
    energy s i j = ⟪trial s i, trial s j⟫ := by
  have h0 : (0 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hh : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  simp only [energy, trial, WithLp.prod_inner_apply, real_inner_smul_left,
    real_inner_smul_right, mode_inner h0, mode_inner hh, ← box_eq, pow_add]
  linear_combination
    -((-1:ℝ)^i.unpair.2 * (-1:ℝ)^j.unpair.2 *
      box (1/2) i.unpair.1 i.unpair.2 j.unpair.1 j.unpair.2) * Real.sq_sqrt hs

lemma increment_nonneg {s : ℝ} (hs : 0 < s) {U : Fields} (h : IsWeakField s U) (k : ℕ) :
    0 ≤ increment (energy s) mouth k :=
  gram_increment_nonneg _ _ (trial s) U (energy_eq hs.le) (fun i => (h.2 i).symm) k

theorem series_for_weak_field {s : ℝ} (hs : 0 < s) {U : Fields} (h : IsWeakField s U) :
    HasSum (increment (energy s) mouth) (‖U‖^2) :=
  gram_hasSum _ _ (trial s) U (energy_eq hs.le) (fun i => (h.2 i).symm) h.1

theorem correction_eq {s : ℝ} (hs : 0 < s) {U : Fields} (h : IsWeakField s U) :
    correction s = ‖U‖^2 :=
  (series_for_weak_field hs h).tsum_eq

/-- Solutions to the weak equation coincide, with no assumed regularity at the rim. -/
theorem field_unique {s : ℝ} {U W : Fields} (hu : IsWeakField s U) (hw : IsWeakField s W) :
    U = W := by
  let A : Set Fields := {x | ⟪x, U-W⟫ = 0}
  have hclosed : IsClosed A := isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hsubset : closure (↑(Submodule.span ℝ (Set.range (trial s))) : Set Fields) ⊆ A := by
    refine closure_minimal ?_ hclosed
    intro x hx
    change ⟪x, U-W⟫ = 0
    change x ∈ Submodule.span ℝ (Set.range (trial s)) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [inner_sub_right, hu.2, hw.2, sub_self]
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  have hu' : ⟪U, U-W⟫ = 0 := hsubset hu.1
  have hw' : ⟪W, U-W⟫ = 0 := hsubset hw.1
  have he : ⟪U-W, U-W⟫ = 0 := by rw [inner_sub_left, hu', hw', sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp he)

def RationalEntry (f : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = f

lemma entry_rat (s : ℚ) (i j : ℕ) : RationalEntry (energy s i j) := by
  obtain ⟨u,hu⟩ := box_rat 0 i.unpair.1 i.unpair.2 j.unpair.1 j.unpair.2
  obtain ⟨w,hw⟩ := box_rat (1/2) i.unpair.1 i.unpair.2 j.unpair.1 j.unpair.2
  norm_num at hu hw
  refine ⟨u + s * (-1:ℚ)^(i.unpair.2 + j.unpair.2) * w, ?_⟩
  push_cast
  simp only [hu, hw, energy]

lemma trace_rat (i : ℕ) : RationalEntry (mouth i) := by
  unfold mouth
  split
  · refine ⟨(1 - (1 / 2 : ℚ)^(i.unpair.1+1)) / ((i.unpair.1:ℚ)+1), ?_⟩
    push_cast
    rfl
  exact ⟨0, by simp⟩

lemma rational_stage (s : ℚ) (k : ℕ) :
    (∀ i j, RationalEntry ((stage (energy s) mouth k).1 i j)) ∧
    (∀ i, RationalEntry ((stage (energy s) mouth k).2 i)) := by
  induction k with
  | zero => exact ⟨entry_rat s, trace_rat⟩
  | succ k h =>
    obtain ⟨d,hd⟩ := h.1 k k
    constructor
    · intro i j
      obtain ⟨a,ha⟩ := h.1 i j
      obtain ⟨b,hb⟩ := h.1 i k
      obtain ⟨c,hc⟩ := h.1 k j
      exact ⟨a - b*c/d, by push_cast; rw [ha, hb, hc, hd]; rfl⟩
    · intro i
      obtain ⟨a,ha⟩ := h.2 i
      obtain ⟨b,hb⟩ := h.1 i k
      obtain ⟨c,hc⟩ := h.2 k
      exact ⟨a - b*c/d, by push_cast; rw [ha, hb, hc, hd]; rfl⟩

theorem rational_increment (s : ℚ) (k : ℕ) :
    RationalEntry (increment (energy s) mouth k) := by
  obtain ⟨a,ha⟩ := (rational_stage s k).2 k
  obtain ⟨d,hd⟩ := (rational_stage s k).1 k k
  exact ⟨a^2/d, by push_cast; rw [ha, hd]; rfl⟩

end Maxwell

#print axioms Maxwell.correction_eq
#print axioms Maxwell.field_unique
#print axioms Maxwell.rational_increment
