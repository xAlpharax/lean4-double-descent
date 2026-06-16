import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open Real

/-!
  From Chapter 2, Section 2.3 of the thesis:
  "Teorema 2.3.2 Marginea lui Chernoff"

  This theorem provides an exponential bound on the tail probability of a random variable.
-/

-- We axiomatize the basic probability space concepts
axiom Ω : Type
axiom P : (Ω → Prop) → ℝ
axiom E : (Ω → ℝ) → ℝ

-- Teorema 2.3.1: Inegalitatea lui Markov (Markov's Inequality)
-- If Y is a non-negative random variable and a > 0, then P(Y ≥ a) ≤ E[Y] / a
axiom markov_inequality (Y : Ω → ℝ) (a : ℝ) (hY : ∀ ω, 0 ≤ Y ω) (ha : 0 < a) :
    P (fun ω => Y ω ≥ a) ≤ E Y / a

-- Axiom: If two events are logically equivalent for all outcomes, their probabilities are equal.
axiom P_equiv (A B : Ω → Prop) (h : ∀ ω, A ω ↔ B ω) :
    P A = P B

-- Teorema 2.3.2: Marginea lui Chernoff
theorem chernoff_bound (X : Ω → ℝ) (ε s : ℝ) (hs : 0 < s) :
    P (fun ω => X ω ≥ ε) ≤ exp (-(s * ε)) * E (fun ω => exp (s * X ω)) := by

  -- Step 1: The event {X ≥ ε} is mathematically equivalent to {exp(sX) ≥ exp(sε)}
  have h_event_eq : P (fun ω => X ω ≥ ε) = P (fun ω => exp (s * X ω) ≥ exp (s * ε)) := by
    apply P_equiv
    intro ω
    constructor
    · intro h
      -- If X ≥ ε, then sX ≥ sε (since s > 0)
      have h1 : s * ε ≤ s * X ω := by nlinarith
      -- Since the exponential function is strictly increasing, exp(sε) ≤ exp(sX)
      exact exp_le_exp.mpr h1
    · intro h
      -- If exp(sX) ≥ exp(sε), then sX ≥ sε
      have h1 : s * ε ≤ s * X ω := exp_le_exp.mp h
      -- Since s > 0, we can divide by s to get X ≥ ε
      nlinarith

  -- Rewrite our probability using this equivalent event
  rw [h_event_eq]

  -- Step 2: Apply Markov's Inequality to the random variable Y = exp(sX) and constant a = exp(sε)
  let Y := fun ω => exp (s * X ω)
  let a := exp (s * ε)

  -- We must prove the prerequisites for Markov's inequality: Y ≥ 0 and a > 0.
  -- The exponential function is always strictly positive.
  have hY_nonneg : ∀ ω, 0 ≤ Y ω := fun ω => (exp_pos (s * X ω)).le
  have ha_pos : 0 < a := exp_pos (s * ε)

  -- Apply Markov's inequality
  have h_markov := markov_inequality Y a hY_nonneg ha_pos

  -- Step 3: Algebraic rearrangement
  -- Markov gives us: P(Y ≥ a) ≤ E[Y] / exp(sε)
  -- We need to show this is equal to exp(-sε) * E[Y]
  have h_alg : E Y / a = exp (-(s * ε)) * E Y := by
    -- Expand the definition of 'a'
    dsimp [a]
    -- Use the property that exp(-x) = 1 / exp(x)
    rw [exp_neg]
    -- The rest is basic algebra: E[Y] * (1 / exp(sε)) = E[Y] / exp(sε)
    ring

  -- Combine the Markov bound with our algebraic rearrangement
  linarith
