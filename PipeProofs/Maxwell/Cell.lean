module

public import PipeProofs.Maxwell.Core
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Dirichlet integrals on the two cells of the axisymmetric junction.
The coordinates are u = 1/(1+r²), t = |z|/(1+|z|). We orient axes in
the direction of increasing cell coordinates and absorb the square
root of the radial volume element into both components. -/

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Maxwell

lemma component_inner (a b c d : ℕ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (t : ℝ) :
    ⟪component a b (u,t), component c d (u,t)⟫ = density a b c d u t := by
  have he : Real.sqrt (u*(1-u)) * Real.sqrt (u*(1-u)) = u*(1-u) :=
    Real.mul_self_sqrt (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
  simp only [component, WithLp.prod_inner_apply, Real.inner_apply,
    density, pow_add]
  linear_combination
    4 * u^a * u^c * u^2 * ((a:ℝ)+2) * ((c:ℝ)+2) * (1+t)^2 * t^b * t^d * he

lemma mode_inner {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (a b c d : ℕ) :
    ⟪mode p a b, mode p c d⟫ =
      ∫ u in p..1, ∫ t in (0:ℝ)..1, density a b c d u t := by
  have hcont : Continuous (fun z : ℝ × ℝ => density a b c d z.1 z.2) := by
    unfold density zr
    fun_prop
  have hint : IntegrableOn (fun z : ℝ × ℝ => density a b c d z.1 z.2) (rect p) area :=
    (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (rect_sub p)
  rw [MeasureTheory.L2.inner_def]
  simp_rw [intervalIntegral.integral_of_le hp.2, intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  refine Eq.trans ?_ (setIntegral_prod _ hint)
  refine integral_congr_ae ?_
  filter_upwards [(component_mem p a b).coeFn_toLp, (component_mem p c d).coeFn_toLp,
    ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z ha hc hz
  change ⟪(mode p a b) z, (mode p c d) z⟫ = density a b c d z.1 z.2
  unfold mode
  rw [ha,hc]
  exact component_inner a b c d ⟨hp.1.trans (le_of_lt hz.1.1), hz.1.2⟩ z.2

end Maxwell
