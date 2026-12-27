import Maxwell.Core
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Dirichlet integrals on the two cells of the axisymmetric junction.
The coordinates are u = 1/(1+r²), t = |z|/(1+|z|). We orient axes in
the direction of increasing cell coordinates and absorb the square
root of the radial volume element into both components. -/

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Maxwell

abbrev Plane := WithLp 2 (ℝ × ℝ)
abbrev rect (p : ℝ) := Ioc p 1 ×ˢ Ioc (0 : ℝ) 1
abbrev area : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
abbrev cell (p : ℝ) := area.restrict (rect p)
abbrev Flow (p : ℝ) := Lp Plane 2 (cell p)

/-- The weighted gradient of u^(a+2) (1-t²) t^b on the reference cell. -/
def component (a b : ℕ) (x : ℝ × ℝ) : Plane :=
  WithLp.toLp 2
    (2 * Real.sqrt (x.1 * (1-x.1)) * x.1^(a+1) * ((a:ℝ)+2) * (1+x.2) * x.2^b,
      x.1^(a+1) * (1-x.2) * zr b x.2)

lemma component_continuous (a b : ℕ) : Continuous (component a b) := by
  unfold component zr
  fun_prop

lemma rect_sub (p : ℝ) : rect p ⊆ Icc p 1 ×ˢ Icc (0:ℝ) 1 :=
  Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

lemma component_mem (p : ℝ) (a b : ℕ) : MemLp (component a b) 2 (cell p) := by
  have compact := (isCompact_Icc (a := p) (b := 1)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))
  have : IsFiniteMeasure (cell p) := by
    constructor
    rw [cell, Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono (rect_sub p)) (compact.measure_lt_top)
  obtain ⟨C, hC⟩ := compact.exists_bound_of_continuousOn
    (component_continuous a b).continuousOn
  refine MemLp.of_bound (component_continuous a b).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with x hx
  exact hC x (rect_sub p hx)

def mode (p : ℝ) (a b : ℕ) : Flow p :=
  (component_mem p a b).toLp (component a b)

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

abbrev Fields := WithLp 2 (Flow 0 × Flow (1/2))

def trial (s : ℝ) (i : ℕ) : Fields :=
  let a := i.unpair.1
  let b := i.unpair.2
  WithLp.toLp 2 (mode 0 a b, (Real.sqrt s * (-1:ℝ)^b) • mode (1/2) a b)

def mouth (i : ℕ) : ℝ :=
  if i.unpair.2 = 0 then monomialInt (1/2) i.unpair.1 else 0

def IsWeakField (s : ℝ) (U : Fields) : Prop :=
  U ∈ closure (↑(Submodule.span ℝ (Set.range (trial s))) : Set Fields) ∧
    ∀ i, ⟪trial s i, U⟫ = mouth i

end Maxwell
