module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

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
