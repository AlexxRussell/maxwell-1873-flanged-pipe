import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Compact

/- Maxwell.TraceGraph -/
section
/-! A quadratic one-sided estimate for a trace is enough for existence.
Project a vertical vector onto the closure of the graph. -/
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace Maxwell
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def graph (v : ℕ → H) (l : ℕ → ℝ) : Submodule ℝ (WithLp 2 (H × ℝ)) :=
  Submodule.span ℝ (range (fun i => WithLp.toLp 2 (v i,l i)))

lemma graph_first (v : ℕ → H) (l : ℕ → ℝ) (x : WithLp 2 (H × ℝ))
    (hx : x ∈ graph v l) : x.fst ∈ Submodule.span ℝ (range v) := by
  unfold graph at hx
  induction hx using Submodule.span_induction with
  | mem y h =>
    obtain ⟨i,rfl⟩ := h
    exact Submodule.subset_span (mem_range_self i)
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx

theorem by_graph [CompleteSpace H] (v : ℕ → H) (l : ℕ → ℝ)
    (bound : ∀ x ∈ graph v l, x.snd ≤ 8 + ‖x.fst‖^2) :
    ∃ U ∈ closure (↑(Submodule.span ℝ (range v)) : Set H), ∀ i, ⟪v i, U⟫ = l i := by
  let K := (graph v l).topologicalClosure
  let A := Submodule.span ℝ (range v)
  let p : WithLp 2 (H × ℝ) := WithLp.toLp 2 (0,9)
  have hK : (K : Set _) ⊆ {x : WithLp 2 (H × ℝ) | x.snd ≤ 8 + ‖x.fst‖^2} := by
    refine closure_minimal (fun x hx => bound x hx) ?_
    exact isClosed_le (WithLp.continuous_snd 2 H ℝ)
      (continuous_const.add ((WithLp.continuous_fst 2 H ℝ).norm.pow 2))
  have hp : p ∉ K := by
    intro h
    have : (9:ℝ) ≤ 8 + ‖(0:H)‖^2 := hK h
    norm_num at this
  obtain ⟨y,hy,z,hz,hp'⟩ := K.exists_add_mem_mem_orthogonal p
  have hz0 : z.snd ≠ 0 := by
    intro e
    have e₀ : ⟪p,z⟫ = 0 := by
      change ⟪(0:H),z.fst⟫ + ⟪(9:ℝ),z.snd⟫ = 0
      rw [e,inner_zero_left,inner_zero_right,add_zero]
    rw [hp',inner_add_left,(K.mem_orthogonal z).mp hz y hy,zero_add] at e₀
    apply hp
    rwa [hp',inner_self_eq_zero.mp e₀,add_zero]
  have hsub : (K : Set (WithLp 2 (H × ℝ))) ⊆ (@WithLp.fst 2 H ℝ) ⁻¹' (A.topologicalClosure : Set H) := by
    refine closure_minimal ?_ (A.isClosed_topologicalClosure.preimage (WithLp.continuous_fst 2 H ℝ))
    intro x hx
    exact A.le_topologicalClosure (graph_first v l x hx)
  have hzf : z.fst ∈ A.topologicalClosure := by
    have he : (0:H) = y.fst + z.fst := congrArg WithLp.fst hp'
    rw [show z.fst = -y.fst from eq_neg_of_add_eq_zero_right he.symm]
    exact A.topologicalClosure.neg_mem (hsub hy)
  refine ⟨(-z.snd⁻¹) • z.fst,A.topologicalClosure.smul_mem _ hzf,fun i => ?_⟩
  have hmem : WithLp.toLp 2 (v i,l i) ∈ K :=
    (graph v l).le_topologicalClosure (Submodule.subset_span ⟨i,rfl⟩)
  have hi : ⟪v i,z.fst⟫ + ⟪l i,z.snd⟫ = 0 := (K.mem_orthogonal z).mp hz _ hmem
  rw [Real.inner_apply] at hi
  rw [real_inner_smul_right,eq_neg_of_add_eq_zero_left hi]
  field_simp

end Maxwell
end
end

/- Maxwell.Core -/
section
noncomputable section
namespace Maxwell

abbrev Entry := ℕ → ℕ → ℝ
abbrev Trace := ℕ → ℝ

def update (p : Entry × Trace) (k : ℕ) : Entry × Trace :=
  (fun i j => p.1 i j - p.1 i k * p.1 k j / p.1 k k,
   fun i => p.2 i - p.1 i k * p.2 k / p.1 k k)

def stage (A : Entry) (l : Trace) : ℕ → Entry × Trace
  | 0 => (A, l)
  | k + 1 => update (stage A l k) k

def increment (A : Entry) (l : Trace) (k : ℕ) : ℝ :=
  (stage A l k).2 k ^ 2 / (stage A l k).1 k k

def answer (A : Entry) (l : Trace) : ℝ := ∑' k, increment A l k

def monomialInt (p : ℝ) (a : ℕ) : ℝ := (1 - p ^ (a+1)) / ((a : ℝ)+1)

def zr (b : ℕ) (t : ℝ) : ℝ := b * t^(b-1) - ((b : ℝ)+2) * t^(b+1)

def density (a b c d : ℕ) (u t : ℝ) : ℝ :=
  u^(a+c+2) * (4*u*(1-u)*((a : ℝ)+2)*((c : ℝ)+2)*(1+t)^2*t^(b+d) +
    (1-t)^2 * zr b t * zr d t)

def residual (F : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => F
  | k + 1 => fun s => (Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (residual F k)
                      - residual F k s) / s

def moment (F : ℝ → ℝ) (k : ℕ) : ℝ :=
  Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (residual F k)

end Maxwell
end
end

/- Maxwell.Cell -/
section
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
end
end

/- Maxwell.Box -/
section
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
end
end

/- Maxwell.Ray -/
section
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
end
end

/- Maxwell.TraceEnergy -/
section
/-! Pointwise control of the pulled-back trace and its area integral. -/
noncomputable section
open MeasureTheory Set
namespace Maxwell.Ray

lemma r_bounds {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ R t ∧ R t ≤ 1 ∧ R t ≤ 2 * (1-t) := by
  unfold R
  constructor
  · nlinarith [ht.1,ht.2]
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (1-t)]

private lemma radial {u r t : ℝ} (ht : 0 ≤ t) (hu : r^2/2 ≤ u)
    (hl : t^2 ≤ 1-u) :
    r^6 * t^2 ≤ 2 * (2 * Real.sqrt (u * (1-u)) * u * (1+t))^2 := by
  have hp : 0 ≤ u := le_trans (by positivity) hu
  have hq : 0 ≤ 1-u := (sq_nonneg t).trans hl
  have hs : Real.sqrt (u*(1-u)) ^ 2 = u*(1-u) :=
    Real.sq_sqrt (mul_nonneg hp hq)
  calc
    _ = 8 * (r^2/2)^3 * t^2 * (1:ℝ)^2 := by ring
    _ ≤ 8 * u^3 * (1-u) * (1+t)^2 := by
      gcongr
      linarith
    _ = _ := by simp only [mul_pow,hs]; ring

private lemma axial {u r t : ℝ} (hr : 0 ≤ r) (hu : r^2/2 ≤ u)
    (hl : r ≤ 2*(1-t)) : r^6 ≤ 16 * (u * (1-t))^2 := by
  have hp : 0 ≤ u := le_trans (by positivity) hu
  have hq : 0 ≤ 1-t := by linarith
  calc
    _ = 16 * ((r^2/2) * (r/2))^2 := by ring
    _ ≤ _ := by gcongr; linarith

private lemma price {r t x y : ℝ} (a b : ℝ) (hx : r^6 * t^2 ≤ 2 * x^2)
    (hy : r^6 ≤ 16 * y^2) :
    r^4 * (4*t*a-b) ≤ 16 + r^2 * ((x*a)^2 + (y*b)^2) := by
  have h1 := mul_le_mul_of_nonneg_right hx (sq_nonneg (r*a))
  have h2 := mul_le_mul_of_nonneg_right hy (sq_nonneg (r*b))
  have h3 := sq_nonneg (r^4 * (4*t*a+b))
  have h4 := sq_nonneg (r^4 * (4*t*a-b) - 32)
  have h5 := sq_nonneg (r*y*b)
  linarith only [h1,h2,h3,h4,h5]

def weighted (f : (ℝ × ℝ → ℝ)) (z : ℝ × ℝ) := (R z.2)^2 * f (path z)

lemma price_on (g h : (ℝ × ℝ → ℝ)) (z : ℝ × ℝ) (hz : z ∈ rect (1/2)) :
    load g h z ≤ 16 + weighted (fun x => ‖gradient g h x‖^2) z := by
  obtain ⟨hv,ht⟩ := rect_sub _ hz
  obtain ⟨hr,hs,hr'⟩ := r_bounds ht
  let u := (R z.2)^2 * z.1
  have hu : (R z.2)^2 /2 ≤ u := by
    unfold u
    nlinarith [mul_le_mul_of_nonneg_left hv.1 (sq_nonneg (R z.2))]
  have hl : z.2^2 ≤ 1-u := by
    have he : u ≤ R z.2 := calc
      _ ≤ (R z.2)^2 * 1 := mul_le_mul_of_nonneg_left hv.2 (sq_nonneg _)
      _ ≤ _ := by nlinarith
    unfold R at he
    linarith
  simp only [load,weighted,gradient,WithLp.prod_norm_sq_eq_of_L2,
    WithLp.fst,WithLp.snd,Real.norm_eq_abs,sq_abs]
  exact price _ _ (radial ht.1 hu hl) (axial hr hu hr')

lemma scaled (f : ℝ → ℝ) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) :
    (∫ v in Ioc (1/2:ℝ) 1, r^2 * f (r^2 * v)) ≤ ∫ u in Ioc (0:ℝ) 1, f u := by
  rw [← intervalIntegral.integral_of_le (show (1/2:ℝ) ≤ 1 by norm_num),
    ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
    intervalIntegral.integral_const_mul,← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_left]
  exact intervalIntegral.integral_mono_interval (by positivity) (by nlinarith)
    (by nlinarith) (Filter.Eventually.of_forall hn) (hf.intervalIntegrable _ _)

lemma integral_weighted {f : (ℝ × ℝ → ℝ)} (hf : Continuous f) (hn : ∀ z, 0 ≤ f z) :
    (∫ z, weighted f z ∂cell (1/2)) ≤ ∫ z, f z ∂cell 0 := by
  have hF := int_cell hf 0
  have hw : Continuous (weighted f) := by unfold weighted path R; fun_prop
  have hW := int_cell hw (1/2)
  unfold cell area rect at hF hW ⊢
  rw [← Measure.prod_restrict] at hF hW
  rw [← Measure.prod_restrict,← Measure.prod_restrict,integral_prod_symm _ hW,
      integral_prod_symm _ hF]
  refine integral_mono_ae hW.integral_prod_right hF.integral_prod_right ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨hr,hs,_⟩ := r_bounds (Ioc_subset_Icc_self ht)
  exact scaled (fun u => f (u,t)) (by fun_prop) (fun u => hn (u,t)) hr hs

lemma integral_fee : (∫ _z, (16:ℝ) ∂cell (1/2)) = 8 := by
  have hc : Continuous (fun _z : ℝ × ℝ => (16:ℝ)) := continuous_const
  rw [setIntegral_prod _ (int_cell hc (1/2))]
  norm_num [setIntegral_const,Real.volume_real_Ioc]

theorem trace_bound {g h : (ℝ × ℝ → ℝ)} (hg : Continuous g) (hh : Continuous h) :
    (∫ z, load g h z ∂cell (1/2)) ≤ 8 + ∫ z, ‖gradient g h z‖^2 ∂cell 0 := by
  let f : (ℝ × ℝ → ℝ) := fun z => ‖gradient g h z‖^2
  have hf : Continuous f := (cont_grad hg hh).norm.pow 2
  have hw : Continuous (weighted f) := by unfold weighted path R; fun_prop
  have hi := int_cell hw (1/2)
  have hc := int_cell (continuous_const (y := (16:ℝ))) (1/2)
  calc
    _ ≤ ∫ z, (16 + weighted f z) ∂cell (1/2) := by
      refine integral_mono_ae (int_cell (cont_load hg hh) _) (hc.add hi) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
      exact price_on g h z hz
    _ = 8 + ∫ z, weighted f z ∂cell (1/2) := by rw [integral_add hc hi,integral_fee]
    _ ≤ _ := add_le_add le_rfl (integral_weighted hf (fun _ => sq_nonneg _))

end Maxwell.Ray
end
end

/- Maxwell.TraceSpan -/
section
/-! Pass the estimate to finite linear combinations without applying
point evaluation to an arbitrary L² class. -/
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Maxwell.Ray

abbrev Augmented := WithLp 2 (Fields × ℝ)

def Represented (x : Augmented) : Prop :=
  ∃ g h : (ℝ × ℝ → ℝ), Continuous g ∧ Continuous h ∧
    ⇑(x.fst.fst) =ᵐ[cell 0] gradient g h ∧
    x.snd = ∫ z, load g h z ∂cell (1/2)

lemma rep_one (s : ℝ) (i : ℕ) :
    Represented (WithLp.toLp 2 (trial s i,mouth i)) := by
  refine ⟨G i.unpair.1 i.unpair.2,H i.unpair.1 i.unpair.2,?_,?_,?_,(load_mouth i).symm⟩
  · unfold G; fun_prop
  · unfold H zr; fun_prop
  · simp_rw [show gradient (G i.unpair.1 i.unpair.2) (H i.unpair.1 i.unpair.2) =
         component i.unpair.1 i.unpair.2 from funext (basis_grad _ _)]
    exact (component_mem 0 i.unpair.1 i.unpair.2).coeFn_toLp

lemma rep_zero : Represented 0 := by
  refine ⟨0,0,continuous_const,continuous_const,?_,?_⟩
  · filter_upwards [Lp.coeFn_zero (E := Plane) (p := 2) (μ := cell 0)] with z hz
    change (0 : Flow 0) z = _
    rw [hz]
    simp only [gradient,Pi.zero_apply,mul_zero]
    rfl
  · simp [load]

lemma rep_add {x y : Augmented} (hx : Represented x) (hy : Represented y) :
    Represented (x+y) := by
  obtain ⟨a,b,ha,hb,he,hf⟩ := hx
  obtain ⟨g,h,hg,hh,hi,hj⟩ := hy
  refine ⟨a+g,b+h,ha.add hg,hb.add hh,?_,?_⟩
  · filter_upwards [Lp.coeFn_add x.fst.fst y.fst.fst,he,hi] with z hz hz₁ hz₂
    simp only [WithLp.add_fst,hz,Pi.add_apply,hz₁,hz₂,gradient,← WithLp.toLp_add]
    exact congrArg (WithLp.toLp 2) (Prod.ext (mul_add _ _ _).symm (mul_add _ _ _).symm)
  · rw [WithLp.add_snd,hf,hj,← integral_add (int_cell (cont_load ha hb) _)
      (int_cell (cont_load hg hh) _)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [load,Pi.add_apply]
    ring

lemma rep_smul (c : ℝ) {x : Augmented} (hx : Represented x) :
    Represented (c • x) := by
  obtain ⟨a,b,ha,hb,he,hf⟩ := hx
  refine ⟨c • a,c • b,continuous_const.smul ha,continuous_const.smul hb,?_,?_⟩
  · filter_upwards [Lp.coeFn_smul c x.fst.fst,he] with z hz hz₁
    simp only [WithLp.smul_fst,hz,Pi.smul_apply,hz₁,gradient,← WithLp.toLp_smul]
    apply congrArg (WithLp.toLp 2)
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  · rw [WithLp.smul_snd,hf,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [load,Pi.smul_apply,smul_eq_mul]
    ring

theorem finite_estimate (s : ℝ) (x : Augmented) (hx : x ∈ graph (trial s) mouth) :
    x.snd ≤ 8 + ‖x.fst‖^2 := by
  have hr : Represented x := by
    unfold graph at hx
    induction hx using Submodule.span_induction with
    | mem y h =>
      obtain ⟨i,rfl⟩ := h
      exact rep_one s i
    | zero => exact rep_zero
    | add x y _ _ hx hy => exact rep_add hx hy
    | smul c x _ hx => exact rep_smul c hx
  obtain ⟨g,h,hg,hh,hi,hj⟩ := hr
  have he : ‖x.fst.fst‖^2 = ∫ z, ‖gradient g h z‖^2 ∂cell 0 := by
    rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hi] with z hz
    rw [hz,real_inner_self_eq_norm_sq]
  rw [hj,WithLp.prod_norm_sq_eq_of_L2,he]
  exact le_trans (trace_bound hg hh) (add_le_add le_rfl (le_add_of_nonneg_right (sq_nonneg _)))

end Maxwell.Ray
end
end

/- Maxwell.Gram -/
section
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
end
end

/- Maxwell.Projection -/
section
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
end
end

/- Maxwell.Moments -/
section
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
end
end

/- Maxwell.Existence -/
section
/-! All modes and their energies are fixed before solving for the field.
The formula is an absolutely convergent series for each positive conductivity. -/
noncomputable section
open scoped RealInnerProductSpace
namespace Maxwell

theorem exists_unique_field (s : ℝ) : ∃! U, IsWeakField s U := by
  obtain ⟨U,hm,hU⟩ := by_graph (trial s) mouth (Ray.finite_estimate s)
  exact ⟨U,⟨hm,hU⟩,fun _ h => field_unique h ⟨hm,hU⟩⟩

theorem convergent_formula {s : ℝ} (hs : 0 < s) :
    (∀ k, 0 ≤ increment (energy s) mouth k) ∧
    HasSum (increment (energy s) mouth) (correction s) ∧
    (∃! U, IsWeakField s U ∧ correction s = ‖U‖^2) := by
  obtain ⟨U,hU,hu⟩ := exists_unique_field s
  refine ⟨increment_nonneg hs hU,?_,U,⟨hU,correction_eq hs hU⟩,fun _ h => hu _ h.1⟩
  rw [correction_eq hs hU]
  exact series_for_weak_field hs hU

end Maxwell
end
end
