import Maxwell.Core
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Compact

/-!
Recovering a finite measure on the unit interval

On the positive half-line each residual has the same denominator as the original
transform. Its numerator acquires one more factor of x at each step. The kernel
identity gives a right limit independently of the value of the transform at zero.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Maxwell

variable {ν : Measure unitInterval} [IsFiniteMeasure ν] {F : ℝ → ℝ}

private lemma integrable_unitInterval {g : unitInterval → ℝ} (hg : Continuous g) :
    Integrable g ν :=
  (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩).integrable ν

private lemma kernel_integrable (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : unitInterval => (x : ℝ) ^ k / (1 + s * (x : ℝ))) ν := by
  apply integrable_unitInterval
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  exact (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hs.le x.2.1)).ne'

private lemma kernel_gap (ν : Measure unitInterval) [IsFiniteMeasure ν]
    (k : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ x : unitInterval, (x : ℝ) ^ k ∂ν) -
        (∫ x : unitInterval, (x : ℝ) ^ k / (1 + s * (x : ℝ)) ∂ν) =
      s * ∫ x : unitInterval, (x : ℝ) ^ (k + 1) / (1 + s * (x : ℝ)) ∂ν := by
  rw [← integral_sub (integrable_unitInterval (by fun_prop)) (kernel_integrable k hs),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hd : 0 < 1 + s * (x : ℝ) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hs.le x.2.1)
  simp only [pow_succ]
  field_simp
  ring

private lemma kernel_bounds (ν : Measure unitInterval) [IsFiniteMeasure ν]
    (k : ℕ) {s : ℝ} (hs : 0 < s) :
    0 ≤ (∫ x : unitInterval, (x : ℝ) ^ k / (1 + s * (x : ℝ)) ∂ν) ∧
    (∫ x : unitInterval, (x : ℝ) ^ k / (1 + s * (x : ℝ)) ∂ν) ≤
      ∫ x : unitInterval, (x : ℝ) ^ k ∂ν := by
  constructor
  · exact integral_nonneg fun x => div_nonneg (pow_nonneg x.2.1 k)
      (add_nonneg zero_le_one (mul_nonneg hs.le x.2.1))
  · refine integral_mono (kernel_integrable k hs) (integrable_unitInterval (by fun_prop))
      fun x => ?_
    exact div_le_self (pow_nonneg x.2.1 k) (le_add_of_nonneg_right (mul_nonneg hs.le x.2.1))

private lemma tendsto_of_kernel (k : ℕ)
    (h : ∀ s : ℝ, 0 < s → F s = ∫ x : unitInterval, (x : ℝ) ^ k / (1 + s * (x : ℝ)) ∂ν) :
    Tendsto F (𝓝[>] 0) (𝓝 (∫ x : unitInterval, (x : ℝ) ^ k ∂ν)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun s => s * ∫ x : unitInterval, (x : ℝ) ^ (k + 1) ∂ν) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    change 0 < s at hs
    obtain ⟨h₀, h₁⟩ := kernel_bounds ν (k + 1) hs
    rw [h s hs, norm_sub_rev, kernel_gap ν k hs, norm_mul, Real.norm_of_nonneg hs.le,
      Real.norm_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left h₁ hs.le
  · have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using ht.mul_const (∫ x : unitInterval, (x : ℝ) ^ (k + 1) ∂ν)

section Transform

variable (hF : ∀ s : ℝ, 0 < s → F s = ∫ x : unitInterval, 1 / (1 + s * (x : ℝ)) ∂ν)
include hF

/-- The positive-parameter formula for the entire residual sequence. -/
theorem residual_eq_integral (k : ℕ) :
    ∀ s : ℝ, 0 < s → residual F k s =
      ∫ x : unitInterval, (x : ℝ) ^ k / (1 + s * (x : ℝ)) ∂ν := by
  induction k with
  | zero => simpa only [residual, pow_zero] using hF
  | succ k ih =>
    intro s hs
    simp only [residual, (tendsto_of_kernel k ih).limUnder_eq, ih s hs, kernel_gap ν k hs,
      mul_div_cancel_left₀ _ hs.ne']

/-- The actual right limit, including at order zero even if F 0 is arbitrary. -/
theorem tendsto_residual_integral (k : ℕ) :
    Tendsto (residual F k) (𝓝[>] 0) (𝓝 (∫ x : unitInterval, (x : ℝ) ^ k ∂ν)) :=
  tendsto_of_kernel k (residual_eq_integral hF k)

/-- Core's limit operation recovers the k-th power moment. -/
theorem moment_eq_integral (k : ℕ) :
    moment F k = ∫ x : unitInterval, (x : ℝ) ^ k ∂ν :=
  (tendsto_residual_integral hF k).limUnder_eq

theorem tendsto_residual (k : ℕ) :
    Tendsto (residual F k) (𝓝[>] 0) (𝓝 (moment F k)) := by
  rw [moment_eq_integral hF]
  exact tendsto_residual_integral hF k

/-- A concrete sequence of positive rational parameters suffices at every step. -/
theorem tendsto_residual_reciprocal (k : ℕ) :
    Tendsto (fun n : ℕ => residual F k (1 / ((n : ℝ) + 1))) atTop (𝓝 (moment F k)) := by
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => Set.mem_Ioi.mpr (Nat.one_div_pos_of_nat (n := n))⟩
  exact (tendsto_residual hF k).comp ht

theorem moment_zero : moment F 0 = ν.real Set.univ := by
  simp [moment_eq_integral hF]

theorem moment_nonneg (k : ℕ) : 0 ≤ moment F k := by
  rw [moment_eq_integral hF]
  exact integral_nonneg fun x => pow_nonneg x.2.1 k

theorem residual_bounds (k : ℕ) {s : ℝ} (hs : 0 < s) :
    0 ≤ residual F k s ∧ residual F k s ≤ moment F k := by
  rw [residual_eq_integral hF k s hs, moment_eq_integral hF]
  exact kernel_bounds ν k hs

/-- A one-sided error estimate for recovery at a positive parameter. -/
theorem moment_sub_residual_le (k : ℕ) {s : ℝ} (hs : 0 < s) :
    moment F k - residual F k s ≤ s * moment F (k + 1) := by
  rw [moment_eq_integral hF, residual_eq_integral hF k s hs, kernel_gap ν k hs,
    moment_eq_integral hF]
  exact mul_le_mul_of_nonneg_left (kernel_bounds ν (k + 1) hs).2 hs.le

end Transform

/-- Sign-adjusted differences, with order d and starting index k. -/
def momentDiff (m : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => m k
  | d + 1, k => momentDiff m d k - momentDiff m d (k + 1)

/-- Mass assigned to the k-th grid point at degree n. -/
def bernsteinWeight (m : ℕ → ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * momentDiff m (n - k) k

/-- The degree n quadrature computed from the moment sequence and grid values. -/
def bernsteinEstimate (m : ℕ → ℝ) (f : C(unitInterval, ℝ)) (n : ℕ) : ℝ :=
  ∑ k : Fin (n + 1), bernsteinWeight m n k * f (bernstein.z k)

private lemma momentDiff_congr {m m' : ℕ → ℝ} {d k : ℕ}
    (h : ∀ j ≤ k + d, m j = m' j) : momentDiff m d k = momentDiff m' d k := by
  induction d generalizing k with
  | zero => exact h k le_rfl
  | succ d ih =>
    rw [momentDiff, momentDiff, ih (k := k) (fun j hj => h j (by omega)),
      ih (k := k + 1) (fun j hj => h j (by omega))]

/-- No moments beyond index n enter the degree n approximation. -/
theorem bernsteinEstimate_congr {m m' : ℕ → ℝ} {n : ℕ}
    (h : ∀ j ≤ n, m j = m' j) (f : C(unitInterval, ℝ)) :
    bernsteinEstimate m f n = bernsteinEstimate m' f n := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : momentDiff m (n - k.val) k.val = momentDiff m' (n - k.val) k.val :=
    momentDiff_congr (by rwa [Nat.add_sub_of_le k.is_le])
  rw [bernsteinWeight, bernsteinWeight, he]

section Moments

variable {m : ℕ → ℝ} (hm : ∀ k : ℕ, m k = ∫ x : unitInterval, (x : ℝ) ^ k ∂ν)
include hm

/-- Each difference step introduces a factor of 1 - x. -/
theorem momentDiff_eq_integral (d k : ℕ) :
    momentDiff m d k = ∫ x : unitInterval, (x : ℝ) ^ k * (1 - (x : ℝ)) ^ d ∂ν := by
  induction d generalizing k with
  | zero => simp [momentDiff, hm]
  | succ d ih =>
    rw [momentDiff, ih k, ih (k + 1), ← integral_sub
      (integrable_unitInterval (by fun_prop)) (integrable_unitInterval (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [pow_succ]
    ring

theorem momentDiff_nonneg (d k : ℕ) : 0 ≤ momentDiff m d k := by
  rw [momentDiff_eq_integral hm]
  exact integral_nonneg fun x =>
    mul_nonneg (pow_nonneg x.2.1 k) (pow_nonneg (sub_nonneg.mpr x.2.2) d)

theorem bernsteinWeight_eq_integral (n k : ℕ) :
    bernsteinWeight m n k = ∫ x : unitInterval, bernstein n k x ∂ν := by
  rw [bernsteinWeight, momentDiff_eq_integral hm, ← integral_const_mul]
  simp only [bernstein_apply, mul_assoc]

theorem bernsteinWeight_nonneg (n k : ℕ) : 0 ≤ bernsteinWeight m n k :=
  mul_nonneg (Nat.cast_nonneg _) (momentDiff_nonneg hm _ _)

theorem sum_bernsteinWeight (n : ℕ) :
    (∑ k : Fin (n + 1), bernsteinWeight m n k) = m 0 := by
  simp_rw [bernsteinWeight_eq_integral hm]
  rw [← integral_finsetSum, hm 0]
  · simp only [bernstein.probability, pow_zero]
  · exact fun k _ => integrable_unitInterval (bernstein n k).continuous

theorem bernsteinEstimate_nonneg {f : C(unitInterval, ℝ)} (hf : ∀ x, 0 ≤ f x)
    (n : ℕ) : 0 ≤ bernsteinEstimate m f n :=
  Finset.sum_nonneg fun k _ => mul_nonneg (bernsteinWeight_nonneg hm n k) (hf _)

theorem bernsteinEstimate_eq_integral (f : C(unitInterval, ℝ)) (n : ℕ) :
    bernsteinEstimate m f n = ∫ x : unitInterval, bernsteinApproximation n f x ∂ν := by
  unfold bernsteinEstimate
  simp_rw [bernsteinWeight_eq_integral hm, ← integral_mul_const]
  rw [← integral_finsetSum]
  · simp only [bernsteinApproximation.apply, smul_eq_mul]
  · exact fun k _ => integrable_unitInterval ((bernstein n k).continuous.mul continuous_const)

/-- The integration error is bounded by the uniform error times the total mass. -/
theorem norm_bernsteinEstimate_sub_integral_le (f : C(unitInterval, ℝ)) (n : ℕ) :
    ‖bernsteinEstimate m f n - ∫ x : unitInterval, f x ∂ν‖ ≤
      ‖bernsteinApproximation n f - f‖ * ν.real Set.univ := by
  rw [bernsteinEstimate_eq_integral hm, ← integral_sub
    (integrable_unitInterval (bernsteinApproximation n f).continuous)
    (integrable_unitInterval f.continuous)]
  exact norm_integral_le_of_norm_le_const
    (ae_of_all _ fun x => (bernsteinApproximation n f - f).norm_coe_le_norm x)

theorem tendsto_bernsteinEstimate_of_moments (f : C(unitInterval, ℝ)) :
    Tendsto (bernsteinEstimate m f) atTop (𝓝 (∫ x : unitInterval, f x ∂ν)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (norm_bernsteinEstimate_sub_integral_le hm f) ?_
  simpa only [zero_mul] using
    (tendsto_iff_norm_sub_tendsto_zero.mp (bernsteinApproximation_uniform f)).mul_const
      (ν.real Set.univ)

/-- A common moment sequence determines the finite measure on the unit interval. -/
theorem measure_eq_of_moments {ν' : Measure unitInterval} [IsFiniteMeasure ν']
    (hm' : ∀ k : ℕ, m k = ∫ x : unitInterval, (x : ℝ) ^ k ∂ν') : ν = ν' := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact tendsto_nhds_unique (tendsto_bernsteinEstimate_of_moments hm f.toContinuousMap)
    (tendsto_bernsteinEstimate_of_moments hm' f.toContinuousMap)

end Moments

variable (hF : ∀ s : ℝ, 0 < s → F s = ∫ x : unitInterval, 1 / (1 + s * (x : ℝ)) ∂ν)
include hF

/-- Recover the integral of a continuous test from the positive-parameter data. -/
theorem tendsto_bernsteinEstimate (f : C(unitInterval, ℝ)) :
    Tendsto (bernsteinEstimate (moment F) f) atTop (𝓝 (∫ x : unitInterval, f x ∂ν)) :=
  tendsto_bernsteinEstimate_of_moments (moment_eq_integral hF) f

/-- Two finite measures with the same transform on the positive half-line agree. -/
theorem measure_eq_of_stieltjes {ν' : Measure unitInterval} [IsFiniteMeasure ν']
    (hF' : ∀ s : ℝ, 0 < s → F s = ∫ x : unitInterval, 1 / (1 + s * (x : ℝ)) ∂ν') :
    ν = ν' :=
  measure_eq_of_moments (moment_eq_integral hF) (moment_eq_integral hF')

end Maxwell
