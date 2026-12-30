module

public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Positive lower quadrature

Only one-sided information is needed on the infinitely many coefficients.
The discarded mass controls the error in every weighted sum.
-/

noncomputable section
open Real

namespace Maxwell

theorem missing_mass {m L w : ℕ → ℝ} {κ M θ R T : ℝ}
    (hm : HasSum m κ) (hL : HasSum L M)
    (hw : HasSum (fun j => w j * m j) R) (ht : HasSum (fun j => w j * L j) T)
    (hlo : ∀ j, L j ≤ m j) (hθ : ∀ j, 0 ≤ w j ∧ w j ≤ θ) :
    T ≤ R ∧ R - T ≤ θ * (κ - M) := by
  refine ⟨hasSum_le (fun j => mul_le_mul_of_nonneg_left (hlo j) (hθ j).1) ht hw,
    hasSum_le ?_ (hw.sub ht) ((hm.sub hL).mul_left θ)⟩
  intro j
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_right (hθ j).2 (sub_nonneg.mpr (hlo j))

theorem correction_bounds {m L : ℕ → ℝ} {U c n M T θ : ℝ}
    (hm : HasSum m (U - c)) (hL : HasSum L M)
    (hw : HasSum (fun j => θ^(j+1) * m j) (U - n))
    (ht : HasSum (fun j => θ^(j+1) * L j) T)
    (hlo : ∀ j, L j ≤ m j) (hθ : 0 ≤ θ) (h1 : θ ≤ 1) :
    U - T - θ * (U - c - M) ≤ n ∧ n ≤ U - T := by
  have hb : ∀ j : ℕ, 0 ≤ θ^(j+1) ∧ θ^(j+1) ≤ θ := by
    intro j
    exact ⟨pow_nonneg hθ _, by rw [pow_succ]; exact mul_le_of_le_one_left hθ (pow_le_one₀ hθ h1)⟩
  obtain ⟨a,b⟩ := missing_mass (w := fun j => θ^(j+1)) hm hL hw ht hlo hb
  constructor <;> linarith

namespace Grid

/-- A finite list of scaled, downward-rounded moment bounds, extended by zero. -/
def atGrid (D : ℝ) : List ℕ → ℕ → ℝ
  | [], _ => 0
  | a :: _, 0 => a / D
  | _ :: xs, j+1 => atGrid D xs j

/-- Numerator of the binary weighted sum with denominator 2 ^ length. -/
def binary : List ℕ → ℕ
  | [] => 0
  | a :: xs => a * 2^xs.length + binary xs

theorem total (D : ℝ) (xs : List ℕ) :
    HasSum (atGrid D xs) ((xs.sum:ℝ) / D) := by
  induction xs with
  | nil =>
    simp only [List.sum_nil, Nat.cast_zero, zero_div]
    exact hasSum_zero
  | cons a xs ih =>
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, List.sum_cons,
      Nat.cast_add, add_div, atGrid, add_sub_cancel_left]
    exact ih

theorem weighted (D : ℝ) (h : 0 < D) (xs : List ℕ) :
    HasSum (fun j => (1/2:ℝ)^(j+1) * atGrid D xs j)
      ((binary xs:ℝ) / (2^xs.length * D)) := by
  induction xs with
  | nil =>
    simp only [binary, Nat.cast_zero, zero_div, atGrid, mul_zero]
    exact hasSum_zero
  | cons a xs ih =>
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    convert (ih.mul_left (1/2:ℝ)) using 1
    · ext j
      rw [atGrid, pow_succ' _ (j+1), mul_assoc]
    · simp only [binary, List.length_cons, atGrid, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat, pow_one, pow_succ]
      field_simp
      <;> ring

theorem grid_bounds (D : ℝ) (h : 0 < D) (xs : List ℕ) {m : ℕ → ℝ} {n U c : ℝ}
    (hm : HasSum m (U - c)) (hw : HasSum (fun j => (1/2:ℝ)^(j+1) * m j) (U - n))
    (hlo : ∀ j, atGrid D xs j ≤ m j) :
    U/2 + c/2 + (xs.sum:ℝ)/(2*D) - (binary xs:ℝ)/(2^xs.length * D) ≤ n ∧
    n ≤ U - (binary xs:ℝ)/(2^xs.length * D) := by
  obtain ⟨a,b⟩ := correction_bounds hm (total D xs) hw (weighted D h xs) hlo
    (by norm_num) (by norm_num)
  refine ⟨?_, b⟩
  have eq : (xs.sum:ℝ) / (2*D) = (xs.sum:ℝ)/D/2 := by field_simp
  rw [eq]
  linarith

end Grid

end Maxwell
