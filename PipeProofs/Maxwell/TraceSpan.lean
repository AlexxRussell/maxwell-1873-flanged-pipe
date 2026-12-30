module

public import PipeProofs.Maxwell.TraceGraph
public import PipeProofs.Maxwell.TraceEnergy

@[expose] public section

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
