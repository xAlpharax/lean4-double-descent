import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

open scoped InnerProductSpace

/-!
  Din Capitolul 4 și 5:
  "Proprietatea de normă minimă a pseudo-inversei Moore-Penrose"

  Demonstrăm că dacă β_hat interpolează datele (X β_hat = y) și
  se află în imaginea lui X^T, atunci pentru orice alt β care interpolează datele,
  avem ||β_hat|| ≤ ||β||.
-/

variable {V W : Type}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

variable (X : V →L[ℝ] W)

local notation "X_T" => ContinuousLinearMap.adjoint X

theorem pseudo_inverse_min_norm
    (β β_hat : V)
    (h_eq : X β = X β_hat)
    (h_range : ∃ w : W, X_T w = β_hat) :
    ‖β_hat‖ ≤ ‖β‖ := by

  -- Pasul 1: Demonstrăm că β_hat și (β - β_hat) sunt vectori ortogonali
  have h_ortho : ⟪β_hat, β - β_hat⟫_ℝ = 0 := by
    rcases h_range with ⟨w, hw⟩

    -- Demonstrăm întâi că X(β - β_hat) = 0
    have h_sub : X (β - β_hat) = 0 := by
      rw [ContinuousLinearMap.map_sub]
      exact sub_eq_zero.mpr h_eq

    -- Înlocuim DOAR PRIMUL β_hat (cel din stânga) cu X_T w
    nth_rw 1 [← hw]
    -- Mutăm X_T în partea dreaptă a produsului scalar
    rw [ContinuousLinearMap.adjoint_inner_left]
    -- Înlocuim X (β - β_hat) cu 0
    rw [h_sub]
    -- Produsul scalar cu 0 este 0
    exact inner_zero_right w

  -- Pasul 2: Aplicăm Teorema lui Pitagora
  have h_expand : ‖β‖^2 = ‖β_hat‖^2 + ‖β - β_hat‖^2 := by
    have h_beta : β = β_hat + (β - β_hat) := by abel
    -- Înlocuim DOAR PRIMUL β (cel din stânga egalității)
    nth_rw 1 [h_beta]
    -- Expandăm norma sumei: ||x+y||^2 = ||x||^2 + ||y||^2 + 2<x,y>
    rw [norm_add_sq_real]
    -- Înlocuim produsul scalar cu 0
    rw [h_ortho]
    ring

  -- Pasul 3: Deoarece ‖β - β_hat‖^2 ≥ 0, deducem că ‖β_hat‖^2 ≤ ‖β‖^2
  have h_sq_le : ‖β_hat‖^2 ≤ ‖β‖^2 := by
    have h_pos : 0 ≤ ‖β - β_hat‖^2 := sq_nonneg ‖β - β_hat‖
    linarith

  -- Pasul 4: Extragem radicalul (normele fiind pozitive)
  nlinarith [norm_nonneg β_hat, norm_nonneg β]
