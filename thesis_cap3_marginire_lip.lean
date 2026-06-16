import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-!
  From Chapter 3, Section 3.3 of the thesis:
  "Teorema 3.3.1 Mărginirea Lipschitz a Rețelelor Neurale"

  We formalize the two core mathematical arguments of the proof:
  1. The base case (a single layer is Lipschitz bounded by the norm of W).
  2. The inductive step (composition of Lipschitz functions).
-/

-- Let V, W, and U be arbitrary vector spaces with a concept of distance (Normed Spaces)
variable {V W U : Type}
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup W] [NormedSpace ℝ W]
variable [NormedAddCommGroup U] [NormedSpace ℝ U]


-- STEP 1: Cazul de bază (L = 1)
-- We prove that for a single layer F(x) = σ(Wx + b),
-- the Lipschitz constant is bounded by K (the norm of W).
lemma layer_lipschitz_bound
    (W_map : V →ₗ[ℝ] W) (b : W) (σ : W → W) (K : ℝ)
    (hW_bound : ∀ v : V, ‖W_map v‖ ≤ K * ‖v‖)                 -- W is bounded by K
    (hσ_lip : ∀ w1 w2 : W, ‖σ w1 - σ w2‖ ≤ ‖w1 - w2‖) :       -- σ is 1-Lipschitz
    ∀ x y : V, ‖σ (W_map x + b) - σ (W_map y + b)‖ ≤ K * ‖x - y‖ := by

  intro x y

  -- Step 1a: Apply the 1-Lipschitz property of the activation function σ
  -- ‖σ(Wx + b) - σ(Wy + b)‖ ≤ ‖(Wx + b) - (Wy + b)‖
  have h1 : ‖σ (W_map x + b) - σ (W_map y + b)‖ ≤ ‖(W_map x + b) - (W_map y + b)‖ :=
    hσ_lip (W_map x + b) (W_map y + b)

  -- Step 1b: Algebraic simplification inside the norm
  -- We prove that (Wx + b) - (Wy + b) = W(x - y)
  have h2 : (W_map x + b) - (W_map y + b) = W_map (x - y) := by
    -- `LinearMap.map_sub` tells Lean that W(x - y) = Wx - Wy
    rw [LinearMap.map_sub]
    -- `abel` is a tactic specifically for simplifying addition/subtraction in vector spaces.
    -- It automatically cancels out the `+ b` and `- b`.
    abel

  -- Substitute our algebraic simplification into our inequality
  rw [h2] at h1

  -- Step 1c: Apply the spectral norm bound of the weight matrix W
  -- ‖W(x - y)‖ ≤ K * ‖x - y‖
  have h3 : ‖W_map (x - y)‖ ≤ K * ‖x - y‖ := hW_bound (x - y)

  -- `linarith` combines h1 and h3 to finish the proof.
  linarith


-- STEP 2: Pasul inductiv (Composition)
-- We prove that if F is KF-Lipschitz and G is KG-Lipschitz,
-- then their composition F(G(x)) is (KF * KG)-Lipschitz.
omit [NormedSpace ℝ V] [NormedSpace ℝ W] [NormedSpace ℝ U] in
lemma network_composition_bound
    (F : W → U) (G : V → W) (KF KG : ℝ)
    (hF : ∀ w1 w2, ‖F w1 - F w2‖ ≤ KF * ‖w1 - w2‖)
    (hG : ∀ v1 v2, ‖G v1 - G v2‖ ≤ KG * ‖v1 - v2‖)
    (hKF_nonneg : 0 ≤ KF) :
    ∀ x y : V, ‖F (G x) - F (G y)‖ ≤ (KF * KG) * ‖x - y‖ := by

  intro x y

  -- Apply the bound for the outer function F
  have h1 : ‖F (G x) - F (G y)‖ ≤ KF * ‖G x - G y‖ := hF (G x) (G y)

  -- Apply the bound for the inner function G
  have h2 : ‖G x - G y‖ ≤ KG * ‖x - y‖ := hG x y

  -- We now have:
  -- 1) ‖F(Gx) - F(Gy)‖ ≤ KF * ‖Gx - Gy‖
  -- 2) ‖Gx - Gy‖ ≤ KG * ‖x - y‖
  -- We need to multiply inequality (2) by KF.
  -- Because multiplying inequalities is non-linear, `linarith` fails here.
  -- Instead, we use `nlinarith` (Non-Linear Arithmetic), which knows how to
  -- multiply inequalities as long as we provide the proof that KF ≥ 0 (`hKF_nonneg`).
  nlinarith
