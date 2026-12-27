import Maxwell.Core
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Maxwell

open intervalIntegral

/-- The monomial moment, in particular the mouth trace for `p = 1/2` and `b = 0`. -/
theorem monomialInt_eq (p : ℝ) (a : ℕ) :
    monomialInt p a = ∫ u in p..1, u ^ a := by
  rw [integral_pow, one_pow, monomialInt]

/-- Energy on one box before the wire sign and conductivity factor.
The moments `q 2` and `q (-2)` use the weights `(1+t)²` and `(1-t)²`.
The coefficient of the lower power in each `zr` vanishes at index zero. -/
def box (p : ℝ) (a b c d : ℕ) : ℝ :=
  let k := a + c + 2
  let q (r : ℝ) (n : ℕ) :=
    monomialInt 0 n + r * monomialInt 0 (n + 1) + monomialInt 0 (n + 2)
  let z (i : ℕ) :=
    (b : ℝ) * q (-2) (i + (b - 1)) - ((b : ℝ) + 2) * q (-2) (i + (b + 1))
  (monomialInt p (k + 1) - monomialInt p (k + 2)) *
      (4 * ((a : ℝ) + 2) * ((c : ℝ) + 2) * q 2 (b + d)) +
    monomialInt p k * ((d : ℝ) * z (d - 1) - ((d : ℝ) + 2) * z (d + 1))

/-- Every rational lower endpoint gives a rational entry. -/
theorem box_rat (p : ℚ) (a b c d : ℕ) :
    ∃ q : ℚ, (q : ℝ) = box p a b c d := by
  simp only [box, monomialInt, ← Rat.cast_zero (α := ℝ), ← Rat.cast_one (α := ℝ),
    ← Rat.cast_ofNat (α := ℝ), ← Rat.cast_natCast (α := ℝ), ← Rat.cast_neg, ← Rat.cast_pow,
    ← Rat.cast_mul, ← Rat.cast_add, ← Rat.cast_sub, ← Rat.cast_div]
  exact ⟨_, rfl⟩

private theorem integral_quadratic (r : ℝ) (n : ℕ) :
    (∫ t in (0 : ℝ)..1, (1 + r * t + t ^ 2) * t ^ n) =
      monomialInt 0 n + r * monomialInt 0 (n + 1) + monomialInt 0 (n + 2) := by
  have expand (t : ℝ) : (1 + r * t + t ^ 2) * t ^ n =
      t ^ n + r * t ^ (n + 1) + t ^ (n + 2) := by
    rw [pow_succ t n, pow_add t n 2]
    ring
  simp_rw [expand]
  rw [integral_add, integral_add, integral_const_mul, ← monomialInt_eq,
    ← monomialInt_eq, ← monomialInt_eq]
  all_goals apply Continuous.intervalIntegrable; fun_prop

private theorem integral_zr (b : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t * zr b t) =
      (b : ℝ) * (∫ t in (0 : ℝ)..1, f t * t ^ (b - 1)) -
      ((b : ℝ) + 2) * (∫ t in (0 : ℝ)..1, f t * t ^ (b + 1)) := by
  have expand (t : ℝ) : f t * zr b t =
      (b : ℝ) * (f t * t ^ (b - 1)) - ((b : ℝ) + 2) * (f t * t ^ (b + 1)) := by
    rw [zr, mul_sub, mul_left_comm (f t), mul_left_comm (f t)]
  simp_rw [expand]
  rw [integral_sub, integral_const_mul, integral_const_mul]
  all_goals apply Continuous.intervalIntegrable; fun_prop

private theorem integral_zr_pow (b i : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t * zr b t * t ^ i) =
      (b : ℝ) * (∫ t in (0 : ℝ)..1, f t * t ^ (i + (b - 1))) -
      ((b : ℝ) + 2) * (∫ t in (0 : ℝ)..1, f t * t ^ (i + (b + 1))) := by
  have swap (t : ℝ) : f t * zr b t * t ^ i = f t * t ^ i * zr b t :=
    mul_right_comm _ _ _
  simp_rw [swap]
  rw [integral_zr b]
  · simp only [mul_assoc, ← pow_add]
  · fun_prop

private theorem integral_separated (p : ℝ) (k : ℕ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ u in p..1, ∫ t in (0 : ℝ)..1,
      (u ^ (k + 1) - u ^ (k + 2)) * f t + u ^ k * g t) =
    (monomialInt p (k + 1) - monomialInt p (k + 2)) * (∫ t in (0 : ℝ)..1, f t) +
      monomialInt p k * (∫ t in (0 : ℝ)..1, g t) := by
  have inner (u : ℝ) :
      (∫ t in (0 : ℝ)..1, (u ^ (k + 1) - u ^ (k + 2)) * f t + u ^ k * g t) =
      (u ^ (k + 1) - u ^ (k + 2)) * (∫ t in (0 : ℝ)..1, f t) +
        u ^ k * (∫ t in (0 : ℝ)..1, g t) := by
    rw [integral_add, integral_const_mul, integral_const_mul]
    all_goals apply Continuous.intervalIntegrable; fun_prop
  simp_rw [inner]
  rw [integral_add, integral_mul_const, integral_mul_const, integral_sub,
    ← monomialInt_eq, ← monomialInt_eq, ← monomialInt_eq]
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- The formula holds for oriented intervals, without bounds on `p` or the indices. -/
theorem box_eq (p : ℝ) (a b c d : ℕ) :
    box p a b c d = ∫ u in p..1, ∫ t in (0 : ℝ)..1, density a b c d u t := by
  let k := a + c + 2
  let A := 4 * ((a : ℝ) + 2) * ((c : ℝ) + 2)
  have radial (u : ℝ) : u ^ k * (4 * u * (1 - u) * ((a : ℝ) + 2) * ((c : ℝ) + 2)) =
      (u ^ (k + 1) - u ^ (k + 2)) * A := by
    rw [pow_succ u k, pow_add u k 2]
    unfold A
    ring
  have split (u t : ℝ) : density a b c d u t =
      (u ^ (k + 1) - u ^ (k + 2)) * (A * ((1 + 2 * t + t ^ 2) * t ^ (b + d))) +
        u ^ k * ((1 + -2 * t + t ^ 2) * zr b t * zr d t) := by
    rw [density, mul_add, ← mul_assoc (u ^ k), ← mul_assoc (u ^ k), radial,
      show (1 + t) ^ 2 = 1 + 2 * t + t ^ 2 by ring,
      show (1 - t) ^ 2 = 1 + -2 * t + t ^ 2 by ring]
    simp only [k, mul_assoc]
  simp_rw [split]
  rw [integral_separated, integral_const_mul, integral_zr d,
    integral_zr_pow b (d - 1), integral_zr_pow b (d + 1)]
  · simp only [box, k, A, integral_quadratic]
  all_goals try unfold zr
  all_goals fun_prop

end Maxwell
