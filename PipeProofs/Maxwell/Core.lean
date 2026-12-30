module

public import PipeProofs.Statement
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section
namespace Maxwell

def density (a b c d : ℕ) (u t : ℝ) : ℝ :=
  u^(a+c+2) * (4*u*(1-u)*((a : ℝ)+2)*((c : ℝ)+2)*(1+t)^2*t^(b+d) +
    (1-t)^2 * zr b t * zr d t)

end Maxwell
