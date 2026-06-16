import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

open Matrix
open Finset

/-!
  Din Capitolul 4, Secțiunea 4.2.1:
  "Lema 4.2.1 Invarianța Ciclică a Urmei"
  Demonstrăm că Tr(AB) = Tr(BA) manipulând sumele finite.
-/

-- Definim dimensiunile matricelor ca tipuri finite (fără DecidableEq, nu e nevoie!)
variable {n m : Type} [Fintype n] [Fintype m]

-- Fie A o matrice n x m și B o matrice m x n cu elemente reale
variable (A : Matrix n m ℝ) (B : Matrix m n ℝ)

lemma trace_AB_eq_trace_BA : trace (A * B) = trace (B * A) := by
  -- Desfacem definiția urmei și a înmulțirii matricelor folosind lemele exacte din Mathlib
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

  -- În acest moment, scopul a devenit:
  -- ∑ i, ∑ j, A i j * B j i = ∑ i, ∑ j, B i j * A j i

  -- Interschimbăm ordinea sumelor DOAR în partea stângă (LHS)
  conv_lhs => rw [sum_comm]

  -- Acum structura sumelor este identică pe ambele părți.
  -- Le spunem lui Lean să compare termenii din interiorul sumelor.
  apply sum_congr rfl
  intro i _

  apply sum_congr rfl
  intro j _

  -- Am ajuns la elementele individuale.
  -- Scopul este: A j i * B i j = B i j * A j i
  -- Aceasta este doar comutativitatea înmulțirii pe numere reale.
  ring
