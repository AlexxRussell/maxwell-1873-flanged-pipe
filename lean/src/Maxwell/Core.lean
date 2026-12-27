import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.MeasureTheory.Integral.Bochner.Basic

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
