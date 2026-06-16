import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open Real

/-!
  From Chapter 2, Section 2.3 of the thesis:
  "Lema 2.3.1 Lema lui Hoeffding"

  We formalize the two core steps of the proof:
  1. The probabilistic reduction using convexity and E[X] = 0 (Equation 2.9).
  2. The algebraic substitution p = -a/(b-a) and u = s(b-a).
-/

-- Axiomatizăm spațiul de probabilitate și operatorul de valoare așteptată
axiom Ω : Type
axiom E : (Ω → ℝ) → ℝ

-- Axiomatizăm proprietățile valorii așteptate
axiom E_add : ∀ X Y, E (fun ω => X ω + Y ω) = E X + E Y
axiom E_sub : ∀ X Y, E (fun ω => X ω - Y ω) = E X - E Y
axiom E_cmul : ∀ (c : ℝ) X, E (fun ω => c * X ω) = c * E X
axiom E_const : ∀ c : ℝ, E (fun _ => c) = c
axiom E_mono : ∀ X Y, (∀ ω, X ω ≤ Y ω) → E X ≤ E Y


-- PASUL 1: Demonstrarea Ecuației (2.9) din teză
-- PASUL 1: Demonstrarea Ecuației (2.9) din teză
lemma hoeffding_eq_2_9
    (X : Ω → ℝ) (a b s : ℝ)
    (h_mean : E X = 0)
    -- Ipoteza de convexitate: X e o combinație convexă a capetelor a și b
    (h_convex : ∀ ω, exp (s * X ω) ≤
      (b - X ω) / (b - a) * exp (s * a) + (X ω - a) / (b - a) * exp (s * b)) :
    E (fun ω => exp (s * X ω)) ≤
      b / (b - a) * exp (s * a) - a / (b - a) * exp (s * b) := by

  -- Definim funcția din partea dreaptă a inegalității de convexitate
  let Y := fun ω => (b - X ω) / (b - a) * exp (s * a) + (X ω - a) / (b - a) * exp (s * b)

  -- Aplicăm monotonia valorii așteptate: E[exp(sX)] ≤ E[Y]
  have h1 : E (fun ω => exp (s * X ω)) ≤ E Y := E_mono _ Y h_convex

  -- Reordonăm algebric Y pentru a izola variabila X(ω).
  -- ATENȚIE: Punem constanta în stânga și X ω în dreapta pentru a se potrivi cu E_cmul!
  have hY : Y = fun ω => (b / (b - a) * exp (s * a) - a / (b - a) * exp (s * b)) +
                         (exp (s * b) / (b - a) - exp (s * a) / (b - a)) * X ω := by
    ext ω
    dsimp [Y]
    ring

  -- Înlocuim noua formă a lui Y în inegalitate
  rw [hY] at h1

  -- Aplicăm liniaritatea valorii așteptate
  rw [E_add, E_const, E_cmul] at h1

  -- Aici intervine magia: E[X] = 0, deci termenul cu X dispare!
  rw [h_mean] at h1

  -- Curățăm aritmetica rămasă (ceva * 0 = 0, și adunarea cu 0)
  have h_zero : (exp (s * b) / (b - a) - exp (s * a) / (b - a)) * 0 = 0 := by ring
  rw [h_zero] at h1
  have h_add_zero : (b / (b - a) * exp (s * a) - a / (b - a) * exp (s * b)) + 0 =
                    b / (b - a) * exp (s * a) - a / (b - a) * exp (s * b) := by ring
  rw [h_add_zero] at h1

  -- Am obținut exact Ecuația 2.9!
  exact h1

-- PASUL 2: Substituția algebrică
-- "Pentru a simplifica expresia, notăm p = -a/(b-a) și u = s(b-a)"
lemma hoeffding_substitution (a b s : ℝ) (h_diff : b - a ≠ 0) :
    let p := -a / (b - a)
    let u := s * (b - a)
    b / (b - a) * exp (s * a) - a / (b - a) * exp (s * b) =
      (1 - p) * exp (-p * u) + p * exp ((1 - p) * u) := by

  -- Introducem variabilele locale p și u în context
  intro p u

  -- Demonstrăm că 1 - p = b / (b - a)
  have h_1_minus_p : 1 - p = b / (b - a) := by
    dsimp [p]
    field_simp [h_diff]
    try ring

  -- Demonstrăm că exponentul -p * u = s * a
  have h_exp1 : -p * u = s * a := by
    dsimp [p, u]
    field_simp [h_diff]
    try ring

  -- Demonstrăm că exponentul (1 - p) * u = s * b
  have h_exp2 : (1 - p) * u = s * b := by
    dsimp [p, u]
    field_simp [h_diff]
    try ring

  -- ATENȚIE: Ordinea este crucială!
  -- Rescriem exponenții PRIMII, pentru a nu distruge șablonul (1 - p) * u
  rw [h_exp1, h_exp2, h_1_minus_p]

  -- Mai avem un singur 'p' rămas ca și coeficient, îl desfacem
  dsimp [p]

  -- Ambele părți sunt acum identice!
  ring
