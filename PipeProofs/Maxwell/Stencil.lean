module

public import PipeProofs.Maxwell.Moments
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Finite grids of strictly positive parameters give effective moment estimates. -/
noncomputable section
open MeasureTheory
namespace Maxwell

/-- Normalized alternating differences on a regular grid. -/
def stencil (F : ℝ → ℝ) (h : ℝ) : ℕ → ℕ → ℝ
  | 0, b => F (b * h)
  | k+1, b => (stencil F h k b - stencil F h k (b+1)) / (((k:ℝ)+1)*h)

def bias (h : ℝ) (k b : ℕ) : ℝ :=
  h * ((k:ℝ)+1) * ((b:ℝ) + (k:ℝ)/2)

def noiseGain (h : ℝ) (k : ℕ) : ℝ :=
  2^k / ((k.factorial:ℝ) * h^k)

namespace Stencil

def kernel (h : ℝ) (b : ℕ) : ℕ → unitInterval → ℝ
  | 0, x => 1 / (1 + (b:ℝ)*h*(x:ℝ))
  | k+1, x => (x:ℝ) * kernel h b k x / (1 + ((b:ℝ)+(k:ℝ)+1)*h*(x:ℝ))

variable {h : ℝ} (hh : 0 < h)
include hh

lemma pos (a : ℝ) (ha : 0 ≤ a) (x : unitInterval) : 0 < 1 + a*h*(x:ℝ) :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg ha hh.le) x.2.1)

lemma left (b k : ℕ) (x : unitInterval) :
    (1+(b:ℝ)*h*(x:ℝ)) * kernel h b k x =
    (1+((b:ℝ)+(k:ℝ)+1)*h*(x:ℝ)) * kernel h (b+1) k x := by
  induction k with
  | zero =>
    simp only [kernel, Nat.cast_succ, Nat.cast_zero, add_zero]
    rw [mul_one_div_cancel (pos hh (b:ℝ) (by positivity) x).ne',
      mul_one_div_cancel (pos hh ((b:ℝ)+1) (by positivity) x).ne']
  | succ k ih =>
    simp only [kernel, Nat.cast_succ]
    have he : (b:ℝ)+1+(k:ℝ)+1 = (b:ℝ)+((k:ℝ)+1)+1 := by ring
    rw [he, mul_div_cancel₀ _ (pos hh ((b:ℝ)+((k:ℝ)+1)+1) (by positivity) x).ne']
    rw [← mul_div_assoc, div_eq_iff (pos hh ((b:ℝ)+(k:ℝ)+1) (by positivity) x).ne']
    linear_combination (x:ℝ) * ih

lemma step (b k : ℕ) (x : unitInterval) :
    (kernel h b k x - kernel h (b+1) k x) / (((k:ℝ)+1)*h) =
      kernel h b (k+1) x := by
  rw [kernel, div_eq_div_iff (by positivity) (pos hh ((b:ℝ)+(k:ℝ)+1) (by positivity) x).ne']
  linear_combination left hh b k x

lemma integrable (ν : Measure unitInterval) [IsFiniteMeasure ν] (b k : ℕ) :
    Integrable (kernel h b k) ν := by
  have hc : Continuous (kernel h b k) := by
    induction k with
    | zero =>
      change Continuous (fun x : unitInterval => 1 / (1 + (b:ℝ)*h*(x:ℝ)))
      exact Continuous.div (by fun_prop) (by fun_prop)
        fun x => (pos hh (b:ℝ) (by positivity) x).ne'
    | succ k ih =>
      change Continuous (fun x : unitInterval =>
        (x:ℝ) * kernel h b k x / (1 + ((b:ℝ)+(k:ℝ)+1)*h*(x:ℝ)))
      exact Continuous.div (by fun_prop) (by fun_prop)
        fun x => (pos hh ((b:ℝ)+(k:ℝ)+1) (by positivity) x).ne'
  exact (BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩).integrable ν

lemma bounds (b k : ℕ) (x : unitInterval) :
    0 ≤ kernel h b k x ∧ kernel h b k x ≤ (x:ℝ)^k ∧
      (x:ℝ)^k - kernel h b k x ≤ bias h k b := by
  have hx := x.2.1
  have hx' := x.2.2
  induction k with
  | zero =>
    have hp := pos hh b (by positivity) x
    have hm := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hh.le) hx
    have hu := mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hh.le) hx'
    simp only [kernel, pow_zero, bias, Nat.cast_zero]
    refine ⟨one_div_nonneg.mpr hp.le, div_le_self zero_le_one (by linarith), ?_⟩
    rw [sub_le_comm, le_div_iff₀ hp]
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hh.le) hm]
  | succ k ih =>
    let a := ((b:ℝ)+(k:ℝ)+1)*h
    have ha : 0 ≤ a := by unfold a; positivity
    have hm := mul_nonneg ha hx
    have hp : 0 < 1+a*(x:ℝ) := by linarith
    have hn : 0 ≤ kernel h b (k+1) x :=
      div_nonneg (mul_nonneg hx ih.1) hp.le
    have hu : kernel h b (k+1) x ≤ (x:ℝ)^(k+1) := by
      rw [kernel, pow_succ']
      exact (div_le_self (mul_nonneg hx ih.1) (le_add_of_nonneg_right hm)).trans
        (mul_le_mul_of_nonneg_left ih.2.1 hx)
    refine ⟨hn,hu,?_⟩
    have h1 := mul_le_of_le_one_left (sub_nonneg.mpr ih.2.1) hx'
    have h2 := (mul_le_of_le_one_right hm
      (hu.trans (pow_le_one₀ hx hx'))).trans (mul_le_of_le_one_right ha hx')
    have eq : kernel h b (k+1) x * (1 + a*(x:ℝ)) = (x:ℝ) * kernel h b k x := by
      rw [kernel]
      exact div_mul_cancel₀ _ hp.ne'
    have e : bias h (k+1) b = bias h k b + a := by
      unfold bias a
      push_cast
      ring
    rw [pow_succ', e]
    linarith [ih.2.2]

end Stencil

open Stencil
variable {ν : Measure unitInterval} [IsFiniteMeasure ν] {F G : ℝ → ℝ} {h : ℝ}

theorem stencil_eq_integral (hF : ∀ s : ℝ, 0 < s →
    F s = ∫ x : unitInterval, 1 / (1 + s*(x:ℝ)) ∂ν) (hh : 0 < h)
    (k b : ℕ) (hb : 0 < b) :
    stencil F h k b = ∫ x : unitInterval, kernel h b k x ∂ν := by
  induction k generalizing b with
  | zero =>
    simp only [stencil, kernel, hF _ (mul_pos (Nat.cast_pos.mpr hb) hh)]
  | succ k ih =>
    rw [stencil, ih b hb, ih (b+1) (by omega),
      ← integral_sub (Stencil.integrable hh ν b k) (Stencil.integrable hh ν (b+1) k),
      ← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall (step hh b k))

theorem stencil_error (hF : ∀ s : ℝ, 0 < s →
    F s = ∫ x : unitInterval, 1 / (1 + s*(x:ℝ)) ∂ν) (hh : 0 < h)
    (k b : ℕ) (hb : 0 < b) :
    0 ≤ moment F k - stencil F h k b ∧
    moment F k - stencil F h k b ≤ bias h k b * ν.real Set.univ := by
  have hi : Integrable (fun x : unitInterval => (x:ℝ)^k) ν :=
    (BoundedContinuousFunction.mkOfCompact
      ⟨fun x : unitInterval => (x:ℝ)^k, by fun_prop⟩).integrable ν
  rw [moment_eq_integral hF, stencil_eq_integral hF hh k b hb,
    ← integral_sub hi (Stencil.integrable hh ν b k)]
  refine ⟨integral_nonneg (fun x => sub_nonneg.mpr (bounds hh b k x).2.1), ?_⟩
  have lim := integral_mono (hi.sub (Stencil.integrable hh ν b k))
    (integrable_const (μ := ν) (bias h k b)) (fun x => (bounds hh b k x).2.2)
  simpa only [integral_const, smul_eq_mul, mul_comm, Pi.sub_apply] using lim

theorem stencil_stability (hh : 0 < h) (k b : ℕ) {δ : ℝ}
    (hδ : ∀ i : ℕ, b ≤ i → i ≤ b+k → |G (i*h) - F (i*h)| ≤ δ) :
    |stencil G h k b - stencil F h k b| ≤ noiseGain h k * δ := by
  induction k generalizing b with
  | zero => simpa [stencil, noiseGain] using hδ b le_rfl le_rfl
  | succ k ih =>
    have h₁ := ih b (fun i h₁ h₂ => hδ i h₁ (by omega))
    have h₂ := ih (b+1) (fun i h₁ h₂ => hδ i (by omega) (by omega))
    simp only [stencil]
    rw [← sub_div, abs_div, abs_of_pos (show 0 < ((k:ℝ)+1)*h by positivity)]
    rw [show stencil G h k b - stencil G h k (b+1) -
        (stencil F h k b - stencil F h k (b+1)) =
        stencil G h k b - stencil F h k b - (stencil G h k (b+1) - stencil F h k (b+1)) by ring]
    refine (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h₁ h₂))
      (by positivity)).trans_eq ?_
    unfold noiseGain
    rw [Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    field_simp
    <;> ring

theorem finite_moment_estimate (hF : ∀ s : ℝ, 0 < s →
    F s = ∫ x : unitInterval, 1 / (1 + s*(x:ℝ)) ∂ν) (hh : 0 < h)
    (k : ℕ) {δ : ℝ}
    (hδ : ∀ i : ℕ, 1 ≤ i → i ≤ 1+k → |G (i*h) - F (i*h)| ≤ δ) :
    |moment F k - stencil G h k 1| ≤
      bias h k 1 * ν.real Set.univ + noiseGain h k * δ := by
  obtain ⟨hp,he⟩ := stencil_error hF hh k 1 Nat.one_pos
  have hd := stencil_stability hh k 1 hδ
  rw [abs_sub_comm] at hd
  refine (abs_sub_le _ (stencil F h k 1) _).trans (add_le_add ?_ hd)
  rwa [abs_of_nonneg hp]

end Maxwell
