import Mathlib.Data.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

-- Această comandă "deblochează" notația ⟪x, y⟫_ℝ pentru produsul scalar
open scoped InnerProductSpace

/-!
  From Chapter 3, Section 3.5.1 of the thesis:
  "Lema 3.5.1 Proprietățile matricei A^T A"

  We prove that A^T A is positive semi-definite and that Ker(A^T A) = Ker(A).
-/

-- Let V and W be real Hilbert spaces (complete inner product spaces)
variable {V W : Type}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

-- Let A be a continuous linear map from V to W (representing the matrix A)
variable (A : V →L[ℝ] W)

-- In Lean, the adjoint A* represents the matrix transpose A^T
local notation "A_T" => ContinuousLinearMap.adjoint A


-- Lema 3.5.1, Partea 1: M = A^T A este pozitiv semi-definită
-- Demonstrăm că <v, A^T (A v)> ≥ 0 (echivalent cu v^T A^T A v ≥ 0)
lemma ata_pos_semidef (v : V) :
    0 ≤ ⟪v, A_T (A v)⟫_ℝ := by

  -- The defining property of the adjoint (transpose) is <v, A^T w> = <A v, w>
  -- We apply this to transform <v, A^T (A v)> into <A v, A v>
  rw [ContinuousLinearMap.adjoint_inner_right]

  -- Transformăm produsul scalar <A v, A v> în norma la pătrat ||A v||^2
  rw [real_inner_self_eq_norm_sq]

  -- Pătratul unei norme este mereu ≥ 0, lucru pe care `positivity` îl știe automat
  positivity


-- Lema 3.5.1, Partea 2: Ker(A^T A) = Ker(A)
-- Demonstrăm egalitatea nucleelor (spațiilor nule)
lemma ker_ata_eq_ker_a :
    LinearMap.ker (ContinuousLinearMap.comp A_T A).toLinearMap = LinearMap.ker A.toLinearMap := by

  -- We prove the sets are equal by showing they contain the same elements 'x'
  ext x
  constructor

  · -- Direcția 1: A^T A x = 0 => A x = 0
    intro h
    -- Extragem ecuația A^T (A x) = 0 din ipoteza apartenenței la nucleu
    have h_eq : A_T (A x) = 0 := LinearMap.mem_ker.mp h

    -- Dacă A^T A x = 0, atunci produsul scalar <x, A^T A x> este <x, 0> = 0
    have h1 : ⟪x, A_T (A x)⟫_ℝ = ⟪x, (0 : V)⟫_ℝ := by rw [h_eq]
    rw [inner_zero_right] at h1

    -- Folosim proprietatea adjunctului: <x, A^T (A x)> = <A x, A x>
    rw [ContinuousLinearMap.adjoint_inner_right] at h1

    -- Dacă <A x, A x> = 0, atunci A x = 0 (proprietatea de definire a produsului scalar)
    have h2 : A x = 0 := inner_self_eq_zero.mp h1

    -- Deci x aparține nucleului lui A
    exact LinearMap.mem_ker.mpr h2

  · -- Direcția 2: A x = 0 => A^T A x = 0
    intro h
    have h_eq : A x = 0 := LinearMap.mem_ker.mp h

    -- Vrem să demonstrăm că A^T (A x) = 0
    have h_final : A_T (A x) = 0 := by
      -- Înlocuim A x cu 0
      rw [h_eq]
      -- A^T 0 = 0 (deoarece A^T este o aplicație liniară)
      exact ContinuousLinearMap.map_zero A_T

    exact LinearMap.mem_ker.mpr h_final
