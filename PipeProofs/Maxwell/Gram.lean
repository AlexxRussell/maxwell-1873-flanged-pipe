module

public import PipeProofs.Maxwell.Core
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
The scalar Schur recurrence sums to the squared norm

If `A` is the Gram array of a sequence `v` in a real inner product space and `l` is the
array of inner products of the `v i` with a vector `u` in the closed span of `v`, then the
increments of the scalar recurrence of `Maxwell.Core` are nonnegative and sum to `‖u‖ ^ 2`.
Neither independence of `v` nor positivity of the pivots is assumed.  For a zero pivot the
real division by zero in the recurrence agrees with not deflating at all.
-/

noncomputable section
namespace Maxwell

open Filter Topology
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Remove from `x` its component along `e`.  For `e = 0` this is the identity. -/
def deflate (e x : H) : H := x - (⟪x, e⟫_ℝ / ⟪e, e⟫_ℝ) • e

/-- Deflate successively by the current versions of `v 0, …, v (n - 1)`. -/
def deflation (v : ℕ → H) : ℕ → H → H
  | 0 => fun x => x
  | n + 1 => fun x => deflate (deflation v n (v n)) (deflation v n x)

lemma deflate_add (e x y : H) : deflate e (x + y) = deflate e x + deflate e y := by
  simp only [deflate, inner_add_left, add_div, add_smul]
  abel

lemma deflate_smul (e : H) (c : ℝ) (x : H) : deflate e (c • x) = c • deflate e x := by
  simp only [deflate, real_inner_smul_left, smul_sub, smul_smul, mul_div_assoc]

lemma deflate_zero (e : H) : deflate e 0 = 0 := by
  simp [deflate]

lemma deflate_self (e : H) : deflate e e = 0 := by
  by_cases he : e = 0
  · simp [deflate, he]
  · have h : ⟪e, e⟫_ℝ ≠ 0 := fun h => he (inner_self_eq_zero.mp h)
    rw [deflate, div_self h, one_smul, sub_self]

/-- One simultaneous Schur step is the Gram array of the deflated vectors. -/
lemma inner_deflate (e x y : H) :
    ⟪deflate e x, deflate e y⟫_ℝ = ⟪x, y⟫_ℝ - ⟪x, e⟫_ℝ * ⟪e, y⟫_ℝ / ⟪e, e⟫_ℝ := by
  by_cases he : e = 0
  · simp [deflate, he]
  · have h : ⟪e, e⟫_ℝ ≠ 0 := fun h => he (inner_self_eq_zero.mp h)
    simp only [deflate, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [real_inner_comm e y]
    field_simp
    ring

lemma norm_sq_deflate (e x : H) :
    ‖deflate e x‖ ^ 2 = ‖x‖ ^ 2 - ⟪e, x⟫_ℝ ^ 2 / ⟪e, e⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_deflate,
    real_inner_comm e x, sq]

lemma norm_deflate_le (e x : H) : ‖deflate e x‖ ≤ ‖x‖ := by
  have h : 0 ≤ ⟪e, x⟫_ℝ ^ 2 / ⟪e, e⟫_ℝ := div_nonneg (sq_nonneg _) real_inner_self_nonneg
  have h2 := norm_sq_deflate e x
  exact le_of_sq_le_sq (by linarith) (norm_nonneg x)

lemma deflation_add (v : ℕ → H) (n : ℕ) (x y : H) :
    deflation v n (x + y) = deflation v n x + deflation v n y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [deflation, ih, deflate_add]

lemma deflation_smul (v : ℕ → H) (n : ℕ) (c : ℝ) (x : H) :
    deflation v n (c • x) = c • deflation v n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [deflation, ih, deflate_smul]

lemma deflation_zero (v : ℕ → H) (n : ℕ) : deflation v n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [deflation, ih, deflate_zero]

lemma norm_deflation_le (v : ℕ → H) (n : ℕ) (x : H) : ‖deflation v n x‖ ≤ ‖x‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (norm_deflate_le _ _).trans ih

/-- Once `v i` has served as pivot it stays zero. -/
lemma deflation_eq_zero_of_lt (v : ℕ → H) {i n : ℕ} (h : i < n) :
    deflation v n (v i) = 0 := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero i)
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · simp only [deflation, ih h, deflate_zero]
    · exact deflate_self _

/-- Every vector of the algebraic span is annihilated after finitely many steps. -/
lemma eventually_deflation_eq_zero (v : ℕ → H) {x : H}
    (hx : x ∈ Submodule.span ℝ (Set.range v)) :
    ∀ᶠ n in atTop, deflation v n x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact (eventually_gt_atTop i).mono fun n hn => deflation_eq_zero_of_lt v hn
  | zero => exact Eventually.of_forall fun n => deflation_zero v n
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with n h1 h2
    rw [deflation_add, h1, h2, add_zero]
  | smul c x _ hx =>
    filter_upwards [hx] with n h
    rw [deflation_smul, h, smul_zero]

/-- The residuals of a vector in the closed span tend to zero. -/
lemma tendsto_norm_deflation (v : ℕ → H) {u : H}
    (hu : u ∈ closure (↑(Submodule.span ℝ (Set.range v)) : Set H)) :
    Tendsto (fun n => ‖deflation v n u‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hu ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_deflation_eq_zero v hy)
  refine ⟨N, fun n hn => ?_⟩
  have h : deflation v n u = deflation v n (u - y) := by
    conv_lhs => rw [← sub_add_cancel u y]
    rw [deflation_add, hN n hn, add_zero]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), h]
  exact (norm_deflation_le v n (u - y)).trans_lt (by rwa [← dist_eq_norm])

/-- The scalar recurrence computes the inner products of the deflated vectors. -/
lemma stage_eq_inner (A : Entry) (l : Trace) (v : ℕ → H) (u : H)
    (hA : ∀ i j, A i j = ⟪v i, v j⟫_ℝ) (hl : ∀ i, l i = ⟪v i, u⟫_ℝ) (n : ℕ) :
    (∀ i j, (stage A l n).1 i j = ⟪deflation v n (v i), deflation v n (v j)⟫_ℝ) ∧
      ∀ i, (stage A l n).2 i = ⟪deflation v n (v i), deflation v n u⟫_ℝ := by
  induction n with
  | zero => exact ⟨hA, hl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · intro i j
      simp only [stage, update, deflation, inner_deflate, h1]
    · intro i
      simp only [stage, update, deflation, inner_deflate, h1, h2]

/-- Each increment is the drop of the squared residual norm. -/
lemma increment_eq_sub (A : Entry) (l : Trace) (v : ℕ → H) (u : H)
    (hA : ∀ i j, A i j = ⟪v i, v j⟫_ℝ) (hl : ∀ i, l i = ⟪v i, u⟫_ℝ) (n : ℕ) :
    increment A l n = ‖deflation v n u‖ ^ 2 - ‖deflation v (n + 1) u‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := stage_eq_inner A l v u hA hl n
  simp only [increment, h1, h2, deflation, norm_sq_deflate]
  ring

/-- Finite form: the partial sums miss `‖u‖ ^ 2` by exactly the squared residual norm.
No density assumption is needed here. -/
theorem gram_sum_range (A : Entry) (l : Trace) (v : ℕ → H) (u : H)
    (hA : ∀ i j, A i j = ⟪v i, v j⟫_ℝ) (hl : ∀ i, l i = ⟪v i, u⟫_ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, increment A l k = ‖u‖ ^ 2 - ‖deflation v n u‖ ^ 2 := by
  induction n with
  | zero => simp [deflation]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, increment_eq_sub A l v u hA hl n]
    ring

/-- Every increment is nonnegative, including those with zero pivot. -/
theorem gram_increment_nonneg (A : Entry) (l : Trace) (v : ℕ → H) (u : H)
    (hA : ∀ i j, A i j = ⟪v i, v j⟫_ℝ) (hl : ∀ i, l i = ⟪v i, u⟫_ℝ) (k : ℕ) :
    0 ≤ increment A l k := by
  obtain ⟨h1, _⟩ := stage_eq_inner A l v u hA hl k
  rw [increment, h1]
  exact div_nonneg (sq_nonneg _) real_inner_self_nonneg

/-- The increments of the scalar Schur recurrence sum to the squared norm of `u`. -/
theorem gram_hasSum (A : Entry) (l : Trace) (v : ℕ → H) (u : H)
    (hA : ∀ i j, A i j = ⟪v i, v j⟫_ℝ) (hl : ∀ i, l i = ⟪v i, u⟫_ℝ)
    (hu : u ∈ closure (↑(Submodule.span ℝ (Set.range v)) : Set H)) :
    HasSum (increment A l) (‖u‖ ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (gram_increment_nonneg A l v u hA hl)]
  have h : Tendsto (fun n => ‖u‖ ^ 2 - ‖deflation v n u‖ ^ 2) atTop
      (𝓝 (‖u‖ ^ 2 - 0 ^ 2)) :=
    tendsto_const_nhds.sub ((tendsto_norm_deflation v hu).pow 2)
  simpa only [gram_sum_range A l v u hA hl, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero] using h

/-- The series value `answer A l` is the squared norm of `u`. -/
theorem gram_answer (A : Entry) (l : Trace) (v : ℕ → H) (u : H)
    (hA : ∀ i j, A i j = ⟪v i, v j⟫_ℝ) (hl : ∀ i, l i = ⟪v i, u⟫_ℝ)
    (hu : u ∈ closure (↑(Submodule.span ℝ (Set.range v)) : Set H)) :
    answer A l = ‖u‖ ^ 2 :=
  (gram_hasSum A l v u hA hl hu).tsum_eq

end Maxwell
