module

public import PipeProofs.Maxwell.Cell
public import PipeProofs.Maxwell.Box
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! A family of paths to the point at infinity. They stay entirely
in the upper half space, so the bound will be uniform in the conductivity. -/
noncomputable section
open MeasureTheory Set
namespace Maxwell.Ray

def R (t : ℝ) : ℝ := 1-t^2

def gradient (g h : (ℝ × ℝ → ℝ)) (z : ℝ × ℝ) : Plane :=
  WithLp.toLp 2
    (2 * Real.sqrt (z.1 * (1-z.1)) * z.1 * (1+z.2) * g z,
      z.1 * (1-z.2) * h z)

def path (z : ℝ × ℝ) := ((R z.2)^2 * z.1,z.2)

def load (g h : (ℝ × ℝ → ℝ)) (z : ℝ × ℝ) : ℝ :=
  (R z.2)^4 * (4 * z.2 * g (path z) - h (path z))

lemma cont_grad {g h : (ℝ × ℝ → ℝ)} (hg : Continuous g) (hh : Continuous h) :
    Continuous (gradient g h) := by
  unfold gradient
  fun_prop

lemma cont_load {g h : (ℝ × ℝ → ℝ)} (hg : Continuous g) (hh : Continuous h) :
    Continuous (load g h) := by
  unfold load path R
  fun_prop

lemma int_cell {f : (ℝ × ℝ → ℝ)} (hf : Continuous f) (p : ℝ) :
    Integrable f (cell p) :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (rect_sub p)

def G (a b : ℕ) (z : ℝ × ℝ) := z.1^a * ((a:ℝ)+2) * z.2^b
def H (a b : ℕ) (z : ℝ × ℝ) := z.1^a * zr b z.2

lemma basis_grad (a b : ℕ) (z : ℝ × ℝ) :
    gradient (G a b) (H a b) z = component a b z := by
  unfold gradient G H component
  congr 2 <;> ring

def potential (a b : ℕ) (v t : ℝ) := -v^a * (R t)^(2*a+5) * t^b

lemma ray_deriv (a b : ℕ) (v t : ℝ) : HasDerivAt (potential a b v)
    (load (G a b) (H a b) (v,t)) t := by
  have dr : HasDerivAt R (-(2*t)) t := by
    unfold R
    simpa using! (hasDerivAt_pow 2 t).const_sub 1
  have dh := (((dr.pow (2*a+5)).const_mul (-v^a)).mul (hasDerivAt_pow b t))
  change HasDerivAt (potential a b v)
      ((-v^a * (((2*a+5:ℕ):ℝ) * R t^(2*a+4) * -(2*t))) * t^b +
       (-v^a * R t^(2*a+5)) * ((b:ℝ) * t^(b-1))) t at dh
  convert dh using 1
  simp only [load,path,G,H,zr,mul_pow,← pow_mul,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat]
  cases b with
  | zero => simp; ring
  | succ b =>
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    rw [show R t^(2*a+5) = R t^(2*a+4) * (1-t^2) by
      rw [show 2*a+5 = (2*a+4)+1 by omega,pow_succ]; rfl]
    ring

lemma integral_load (a b : ℕ) (v : ℝ) :
    (∫ t in (0:ℝ)..1, load (G a b) (H a b) (v,t)) = if b = 0 then v^a else 0 := by
  have hc : Continuous (fun t => load (G a b) (H a b) (v,t)) := by
    unfold load path R G H zr
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ray_deriv a b v t)
    (hc.intervalIntegrable _ _)]
  by_cases he : b = 0
  · simp [potential,R,he]
  · simp [potential,R,he,zero_pow he]

lemma load_mouth (i : ℕ) :
    (∫ z, load (G i.unpair.1 i.unpair.2) (H i.unpair.1 i.unpair.2) z ∂cell (1/2)) =
      mouth i := by
  have hc : Continuous (load (G i.unpair.1 i.unpair.2) (H i.unpair.1 i.unpair.2)) := by
    unfold load path R G H zr
    fun_prop
  rw [setIntegral_prod _ (int_cell hc (1/2))]
  simp_rw [← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
    integral_load]
  by_cases he : i.unpair.2 = 0
  · simp only [he,if_true,mouth,monomialInt_eq,
      intervalIntegral.integral_of_le (show (1/2:ℝ) ≤ 1 by norm_num)]
  · simp [mouth,he]

end Maxwell.Ray
