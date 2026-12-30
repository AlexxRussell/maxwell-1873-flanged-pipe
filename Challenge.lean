module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Data.Nat.Pairing
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FunProp
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

noncomputable section

/-!
# Energy series and measure recovery for Maxwell's flanged pipe

The junction of a wire and a massive electrode is mapped to two boxes by u = 1/(1+r^2)
and t = |z|/(1+|z|). The trial fields are weighted gradients of explicit polynomials on
the two boxes, and s > 0 is the resistivity contrast. The number correction s is defined
by an elimination series with explicit entries. The theorems identify it with the squared
norm of the unique weak field in the closed span of the trial fields. They do not derive
the weak formulation from the differential equations of the pipe.

The last two theorems concern an arbitrary finite measure on the unit interval and its
transform F(s) = ∫ 1/(1+sx), as used to recover the spectral measure.
-/

namespace Maxwell
open MeasureTheory Set
open scoped RealInnerProductSpace

/-- Coefficients indexed by pairs of modes, and boundary traces indexed by modes. -/
abbrev Entry := ℕ → ℕ → ℝ

abbrev Trace := ℕ → ℝ

/-- One step of symmetric elimination with pivot k. -/
def update (p : Entry × Trace) (k : ℕ) : Entry × Trace :=
  (fun i j => p.1 i j - p.1 i k * p.1 k j / p.1 k k,
   fun i => p.2 i - p.1 i k * p.2 k / p.1 k k)

/-- The array and trace before step k. -/
def stage (A : Entry) (l : Trace) : ℕ → Entry × Trace
  | 0 => (A, l)
  | k + 1 => update (stage A l k) k

/-- The energy gained at step k. -/
def increment (A : Entry) (l : Trace) (k : ℕ) : ℝ :=
  (stage A l k).2 k ^ 2 / (stage A l k).1 k k

/-- The sum of all energy gains. -/
def answer (A : Entry) (l : Trace) : ℝ := ∑' k, increment A l k

/-- The integral of u^a from p to 1. -/
def monomialInt (p : ℝ) (a : ℕ) : ℝ := (1 - p ^ (a+1)) / ((a : ℝ)+1)

/-- The polynomial factor of the axial derivative. -/
def zr (b : ℕ) (t : ℝ) : ℝ := b * t^(b-1) - ((b : ℝ)+2) * t^(b+1)

/-- The plane of radial and axial components, the box (p,1] × (0,1], and square-integrable fields on it. -/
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

/-- The trial field of order (a,b) on one box. -/
def mode (p : ℝ) (a b : ℕ) : Flow p :=
  (component_mem p a b).toLp (component a b)

/-- A field on the electrode box and one on the wire box. -/
abbrev Fields := WithLp 2 (Flow 0 × Flow (1/2))

/-- The paired trial fields in one sequence, with the wire part scaled by √s and reflected. -/
def trial (s : ℝ) (i : ℕ) : Fields :=
  let a := i.unpair.1
  let b := i.unpair.2
  WithLp.toLp 2 (mode 0 a b, (Real.sqrt s * (-1:ℝ)^b) • mode (1/2) a b)

/-- The value of a trial potential on the mouth, which vanishes unless b = 0. -/
def mouth (i : ℕ) : ℝ :=
  if i.unpair.2 = 0 then monomialInt (1/2) i.unpair.1 else 0

/-- U lies in the closed span of the trial fields and has the prescribed pairings. -/
def IsWeakField (s : ℝ) (U : Fields) : Prop :=
  U ∈ closure (↑(Submodule.span ℝ (Set.range (trial s))) : Set Fields) ∧
    ∀ i, ⟪trial s i, U⟫ = mouth i

/-- For every real s there is exactly one weak field. -/
theorem exists_unique_field (s : ℝ) : ∃! U, IsWeakField s U := by
  sorry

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

/-- The inner product of two trial fields in closed form. -/
def energy (s : ℝ) : Entry := fun i j =>
  let a := i.unpair.1
  let b := i.unpair.2
  let c := j.unpair.1
  let d := j.unpair.2
  box 0 a b c d + s * (-1:ℝ)^(b+d) * box (1/2) a b c d

/-- The correction as a series with elementary entries. -/
def correction (s : ℝ) : ℝ := answer (energy s) mouth

/-- For s > 0 the series has nonnegative terms and converges to correction s, the squared norm of the weak field. -/
theorem convergent_formula {s : ℝ} (hs : 0 < s) :
    (∀ k, 0 ≤ increment (energy s) mouth k) ∧
    HasSum (increment (energy s) mouth) (correction s) ∧
    (∃! U, IsWeakField s U ∧ correction s = ‖U‖^2) := by
  sorry

/-- The real number f is rational. -/
def RationalEntry (f : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = f

/-- For rational s every term of the series is rational. -/
theorem rational_increment (s : ℚ) (k : ℕ) :
    RationalEntry (increment (energy s) mouth k) := by
  sorry

end Maxwell

namespace Maxwell
open Filter MeasureTheory
open scoped Topology

/-- The kth remainder of F after removing its first k limits at zero from the right. -/
def residual (F : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => F
  | k + 1 => fun s => (Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (residual F k)
                      - residual F k s) / s

/-- The kth moment as an iterated right limit at zero. -/
def moment (F : ℝ → ℝ) (k : ℕ) : ℝ :=
  Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (residual F k)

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

/-- The values of F for s > 0 determine all integrals of continuous functions by an explicit limit. -/
theorem tendsto_bernsteinEstimate {ν : Measure unitInterval} [IsFiniteMeasure ν] {F : ℝ → ℝ}
    (hF : ∀ s : ℝ, 0 < s → F s = ∫ x : unitInterval, 1 / (1 + s * (x : ℝ)) ∂ν)
    (f : C(unitInterval, ℝ)) :
    Tendsto (bernsteinEstimate (moment F) f) atTop (𝓝 (∫ x : unitInterval, f x ∂ν)) := by
  sorry

/-- Two finite measures on the unit interval with the same transform for s > 0 are equal. -/
theorem measure_eq_of_stieltjes {ν : Measure unitInterval} [IsFiniteMeasure ν] {F : ℝ → ℝ}
    (hF : ∀ s : ℝ, 0 < s → F s = ∫ x : unitInterval, 1 / (1 + s * (x : ℝ)) ∂ν)
    {ν' : Measure unitInterval} [IsFiniteMeasure ν']
    (hF' : ∀ s : ℝ, 0 < s → F s = ∫ x : unitInterval, 1 / (1 + s * (x : ℝ)) ∂ν') :
    ν = ν' := by
  sorry

end Maxwell
