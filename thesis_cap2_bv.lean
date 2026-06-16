import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
  From Chapter 2, Section 2.2 of the thesis:
  "Teorema 2.2.1 Descompunerea Bias-Varianță pentru Eroarea Pătratică"
-/

-- Let Ω be our sample space (e.g., all possible training sets and noise)
axiom Ω : Type

-- Let E be our expectation operator, taking a random variable (Ω → ℝ) to a real number.
axiom E : (Ω → ℝ) → ℝ

-- We axiomatize the standard properties of expectation (Linearity and Constants)
axiom E_add : ∀ X Y, E (fun ω => X ω + Y ω) = E X + E Y
axiom E_sub : ∀ X Y, E (fun ω => X ω - Y ω) = E X - E Y
axiom E_cmul : ∀ (c : ℝ) X, E (fun ω => c * X ω) = c * E X
axiom E_const : ∀ c : ℝ, E (fun _ => c) = c

-- Now we define the components of our machine learning problem at a fixed test point x:
axiom f_hat : Ω → ℝ   -- The trained model's prediction (random, depends on training data S)
axiom f_star : ℝ      -- The true underlying function value (constant)
axiom ε : Ω → ℝ       -- The random noise in the observation
axiom σ_sq : ℝ        -- The variance of the noise

-- We define f_bar as the expected value of our model's predictions
local notation "f_bar" => E f_hat

-- Assumptions from the thesis (Page 10):
-- 1. The noise has mean zero
axiom h_noise_mean : E ε = 0
-- 2. The noise has variance σ^2 (since mean is 0, E[ε^2] = σ^2)
axiom h_noise_var : E (fun ω => ε ω ^ 2) = σ_sq
-- 3. The noise is independent of the trained model (E[f_hat * ε] = E[f_hat] * E[ε] = 0)
axiom h_indep : E (fun ω => f_hat ω * ε ω) = 0


-- STEP 1: The expected squared error decomposes into Model Error + Irreducible Noise
-- This corresponds exactly to Equation (2.5) in the thesis.
lemma expected_prediction_error :
    E (fun ω => (f_hat ω - (f_star + ε ω))^2) =
    E (fun ω => (f_hat ω - f_star)^2) + σ_sq := by

  -- We first expand the square pointwise for every event ω
  have h_expand : (fun ω => (f_hat ω - (f_star + ε ω))^2) =
    fun ω => (f_hat ω - f_star)^2 - 2 * (f_hat ω * ε ω) + (2 * f_star) * ε ω + ε ω ^ 2 := by
    ext ω; ring

  -- Rewrite our goal using the expansion
  rw [h_expand]

  -- Apply the linearity of the Expectation operator
  rw [E_add, E_add, E_sub, E_cmul, E_cmul]

  -- Substitute our probability assumptions (mean zero, variance, independence)
  rw [h_indep, h_noise_mean, h_noise_var]

  -- Clean up the remaining arithmetic (e.g., multiplying by 0)
  ring


-- STEP 2: The Model Error decomposes into Variance + Bias^2
-- This corresponds to the second half of the proof on page 10.
lemma model_error_decomposition :
    E (fun ω => (f_hat ω - f_star)^2) =
    E (fun ω => (f_hat ω - f_bar)^2) + (f_bar - f_star)^2 := by

  -- Again, we expand the square pointwise by adding and subtracting f_bar
  have h_expand : (fun ω => (f_hat ω - f_star)^2) =
    fun ω => (f_hat ω - f_bar)^2 + (2 * (f_bar - f_star)) * f_hat ω
      - (2 * (f_bar - f_star) * f_bar) + (f_bar - f_star)^2 := by
    ext ω; ring

  rw [h_expand]

  -- Apply linearity and constant rules for Expectation
  rw [E_add, E_sub, E_add, E_cmul, E_const, E_const]

  -- The magic happens here: `E f_hat` is exactly `f_bar`, so the middle terms cancel out!
  ring


-- STEP 3: Teorema 2.2.1 (Final Theorem)
-- We combine the two lemmas to get the final Bias-Variance-Noise decomposition.
theorem bias_variance_tradeoff :
    E (fun ω => (f_hat ω - (f_star + ε ω))^2) =
    (f_bar - f_star)^2 + E (fun ω => (f_hat ω - f_bar)^2) + σ_sq := by

  rw [expected_prediction_error]
  rw [model_error_decomposition]

  -- Rearrange the terms to match the order: Bias^2 + Variance + Noise
  ring
