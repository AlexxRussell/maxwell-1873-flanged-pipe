module

public import PipeProofs.Maxwell.Ray
public import Mathlib.Tactic.GCongr

@[expose] public section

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
