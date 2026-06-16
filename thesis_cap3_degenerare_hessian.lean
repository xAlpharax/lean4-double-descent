import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

-- Deschidem spațiul de nume Finset pentru a putea folosi notația de sumă ∑
open Finset

/-!
  From Chapter 3, Section 3.5.2 of the thesis:
  "Propoziția 3.5.1 Degenerarea Hessianului la Interpolare"

  We prove that at a perfect interpolation global minimum, the residual
  term of the Hessian vanishes, leaving only the Gauss-Newton term.
-/

-- Fie P tipul care indexează parametrii rețelei (ex. 1, 2, ..., P_num)
variable {P : Type} [Fintype P] [DecidableEq P]

-- Fie ι tipul care indexează setul de date (ex. 1, 2, ..., N) și I mulțimea indicilor
variable {ι : Type} (I : Finset ι)

-- F reprezintă predicțiile modelului, iar y etichetele reale pentru fiecare punct i
variable (F y : ι → ℝ)

-- H_GN_comp reprezintă componentele Gauss-Newton (produsele externe ale gradienților)
variable (H_GN_comp : ι → Matrix P P ℝ)

-- HessF reprezintă derivata a doua a modelului (Hessianul lui F) pentru fiecare punct
variable (HessF : ι → Matrix P P ℝ)

-- Definim termenul Gauss-Newton al Hessianului total
def H_GN : Matrix P P ℝ :=
  ∑ i ∈ I, H_GN_comp i

-- Definim termenul Rezidual al Hessianului (Ecuația 3.17 din teză)
-- Folosim `•` pentru înmulțirea unui scalar (F i - y i) cu o matrice (HessF i)
def H_res : Matrix P P ℝ :=
  ∑ i ∈ I, (F i - y i) • HessF i

-- Definim Hessianul Total ca suma celor doi termeni
def H_total : Matrix P P ℝ :=
  H_GN I H_GN_comp + H_res I F y HessF


-- Propoziția 3.5.1: La interpolare perfectă, Hessianul se reduce la termenul Gauss-Newton
omit [Fintype P] [DecidableEq P] in
lemma hessian_degeneracy_at_interpolation
    -- Ipoteza de interpolare perfectă: F(x_i) = y_i pentru orice i din setul de date
    (h_interp : ∀ i ∈ I, F i = y i) :
    H_total I F y H_GN_comp HessF = H_GN I H_GN_comp := by

  -- Desfacem definiția Hessianului total
  dsimp [H_total]

  -- Pasul 1: Demonstrăm că termenul rezidual se anulează complet (H_res = 0)
  have h_res_zero : H_res I F y HessF = 0 := by
    dsimp [H_res]

    -- O sumă este zero dacă fiecare termen individual al sumei este zero
    apply sum_eq_zero
    intro i hi

    -- Aplicăm ipoteza de interpolare pentru punctul curent 'i'
    have h_eq : F i = y i := h_interp i hi

    -- Deducem că eroarea (F_i - y_i) este 0
    have h_err_zero : F i - y i = 0 := sub_eq_zero.mpr h_eq

    -- Înlocuim eroarea cu 0 în înmulțirea scalară
    rw [h_err_zero]

    -- Scalarul 0 înmulțit cu orice matrice dă matricea nulă
    exact zero_smul ℝ (HessF i)

  -- Pasul 2: Înlocuim H_res cu 0 în ecuația Hessianului total
  rw [h_res_zero]

  -- Pasul 3: H_GN + 0 = H_GN
  exact add_zero (H_GN I H_GN_comp)
