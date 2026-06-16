import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
  From Chapter 2, Section 2.3 of the thesis:
  "Teorema 2.3.4 Inegalitatea lui Jensen"

  We prove that for a convex function ϕ, ϕ(E[X]) ≤ E[ϕ(X)].
  The proof relies on the supporting hyperplane property of convex functions.
-/

-- Axiomatize the Probability Space and Expectation operator
axiom Ω : Type
axiom E : (Ω → ℝ) → ℝ

-- Axiomatize Linearity and Constants (same as the Bias-Variance proof)
axiom E_add : ∀ X Y, E (fun ω => X ω + Y ω) = E X + E Y
axiom E_sub : ∀ X Y, E (fun ω => X ω - Y ω) = E X - E Y
axiom E_cmul : ∀ (c : ℝ) X, E (fun ω => c * X ω) = c * E X
axiom E_const : ∀ c : ℝ, E (fun _ => c) = c

-- Axiomatize Monotonicity: If X(ω) ≥ Y(ω) for all ω, then E[X] ≥ E[Y]
-- (The thesis uses this implicitly when applying E to both sides of an inequality)
axiom E_mono : ∀ X Y, (∀ ω, X ω ≥ Y ω) → E X ≥ E Y


-- Teorema 2.3.4: Inegalitatea lui Jensen
theorem jensen_inequality (X : Ω → ℝ) (ϕ : ℝ → ℝ)
    -- The supporting hyperplane property of convex functions (Equation 2.24 in thesis)
    -- "există o constantă c ∈ ℝ astfel încât, pentru orice x ∈ ℝ, ϕ(x) ≥ ϕ(μ) + c(x - μ)"
    (h_convex : ∃ c : ℝ, ∀ x : ℝ, ϕ x ≥ ϕ (E X) + c * (x - E X)) :
    ϕ (E X) ≤ E (fun ω => ϕ (X ω)) := by

  -- Let μ be the expected value of X (μ = E[X])
  set μ := E X

  -- From our convexity hypothesis, extract the slope 'c' of the supporting line at μ
  rcases h_convex with ⟨c, hc⟩

  -- Define the linear lower bound random variable: Y(ω) = ϕ(μ) + c * (X(ω) - μ)
  let Y := fun ω => ϕ μ + c * (X ω - μ)

-- Step 1: Show that ϕ(X) is bounded below by Y for every outcome ω
  -- We write it using ≥ to perfectly match the E_mono axiom
  have h_bound : ∀ ω, (fun ω => ϕ (X ω)) ω ≥ Y ω := by
    intro ω
    -- This is exactly the supporting hyperplane inequality evaluated at X(ω)
    exact hc (X ω)

  -- Step 2: Apply monotonicity of expectation to get E[ϕ(X)] ≥ E[Y]
  have h_E_bound : E (fun ω => ϕ (X ω)) ≥ E Y := E_mono (fun ω => ϕ (X ω)) Y h_bound

  -- Step 3: Calculate E[Y] using linearity
  have h_EY : E Y = ϕ μ := by
    -- Expand the definition of Y
    dsimp [Y]
    -- Apply linearity rules: E[ϕ(μ) + c(X - μ)] = E[ϕ(μ)] + c * E[X - μ]
    rw [E_add, E_const, E_cmul, E_sub, E_const]
    -- Since μ = E[X], the term (E[X] - μ) becomes (μ - μ) = 0.
    -- `ring` handles the algebraic simplification: ϕ(μ) + c * (μ - μ) = ϕ(μ)
    ring

  -- Step 4: Combine the results
  -- We know E[Y] = ϕ(μ) and E[Y] ≤ E[ϕ(X)], therefore ϕ(μ) ≤ E[ϕ(X)]
  linarith
