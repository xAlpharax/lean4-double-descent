import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic

/-!
  From Chapter 5, Section 5.2 of the thesis:
  "Propoziția 5.2.1 Convergența Gradient Descent către Soluția de Normă Minimă"

  The core of this proof is showing that if we initialize Gradient Descent at zero,
  the weights β_t at any step t will always remain in the image (column space) of X^T.
-/

-- Let R_N and R_P be our vector spaces (representing ℝ^N and ℝ^P)
variable {R_N R_P : Type}
variable [AddCommGroup R_N] [Module ℝ R_N]
variable [AddCommGroup R_P] [Module ℝ R_P]

-- Let XT be the linear map representing the matrix transpose X^T : ℝ^N → ℝ^P
variable (XT : R_N →ₗ[ℝ] R_P)

-- Let v be the sequence of vectors v_t = (η/N)(y - X β_t) in ℝ^N at each step t
variable (v : ℕ → R_N)

-- We define the sequence of weights β_t recursively exactly as in the thesis:
-- β_0 = 0
-- β_{t+1} = β_t + X^T v_t
def beta : ℕ → R_P
  | 0 => 0
  | (t + 1) => beta t + XT (v t)

-- The theorem states that for any step t, β_t is in the image of X^T.
-- In Lean, `LinearMap.range XT` represents the image (column space) of XT.
theorem implicit_bias_gd (t : ℕ) : beta XT v t ∈ LinearMap.range XT := by
  -- We prove this by mathematical induction on the step t using Lean 4's structured syntax.
  induction t with
  | zero =>
    -- BASE CASE: t = 0
    -- We need to show that β_0 = 0 is in the image of X^T.
    dsimp [beta]
    -- The image of any linear map is a vector subspace, which always contains 0.
    exact Submodule.zero_mem (LinearMap.range XT)

  | succ t ih =>
    -- INDUCTIVE STEP: assuming β_t is in the image (ih), show β_{t+1} is in the image.
    dsimp [beta]

    -- We know X^T v_t is in the range by the very definition of the range.
    have h_step : XT (v t) ∈ LinearMap.range XT :=
      LinearMap.mem_range_self XT (v t)

    -- The range is a vector subspace, so it is closed under addition.
    -- We add our induction hypothesis (`ih`) and our step (`h_step`).
    exact Submodule.add_mem (LinearMap.range XT) ih h_step
