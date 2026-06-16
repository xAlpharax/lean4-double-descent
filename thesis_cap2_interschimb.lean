import Mathlib.Data.Real.Basic

/-!
  From Chapter 2, Section 2.3 of the thesis:
  "Lema 2.3.4 Interschimbarea Supremului cu Valoarea Așteptată"

  We prove that sup_f E[Z_f] ≤ E[sup_f Z_f].
-/

-- Axiomatizăm spațiul de probabilitate și operatorul de valoare așteptată
axiom Ω : Type
axiom E : (Ω → ℝ) → ℝ

-- Axiomatizăm monotonia valorii așteptate (dacă X ≤ Y, atunci E[X] ≤ E[Y])
axiom E_mono : ∀ X Y, (∀ ω, X ω ≤ Y ω) → E X ≤ E Y

-- Fie H spațiul nostru de ipoteze
variable {H : Type}

-- Fie Z o familie de variabile aleatoare indexate de f ∈ H
variable (Z : H → Ω → ℝ)

-- Definim 'SupZ' ca fiind variabila aleatoare care reprezintă supremul punctual.
-- Proprietatea sa definitorie este că acționează ca un majorant pentru orice Z_f.
variable (SupZ : Ω → ℝ)
variable (h_SupZ_upper_bound : ∀ (f : H) (ω : Ω), Z f ω ≤ SupZ ω)

-- Definim 'SupEZ' ca fiind numărul real care reprezintă supremul mediilor E[Z_f].
-- Proprietatea sa definitorie este că este "cel mai mic majorant" (Least Upper Bound).
-- Adică, dacă B este un majorant pentru toate E[Z_f], atunci SupEZ ≤ B.
variable (SupEZ : ℝ)
variable (h_SupEZ_least_upper_bound : ∀ (B : ℝ), (∀ f : H, E (Z f) ≤ B) → SupEZ ≤ B)

-- Lema 2.3.4: Interschimbarea Supremului cu Valoarea Așteptată
-- Punem toate definițiile și ipotezele direct în semnătura lemei:
lemma sup_expectation_le_expectation_sup
    (Z : H → Ω → ℝ) -- Familia de variabile aleatoare
    (SupZ : Ω → ℝ) -- Supremul punctual
    (SupEZ : ℝ) -- Supremul mediilor
    (h_SupZ_upper_bound : ∀ f ω, Z f ω ≤ SupZ ω) -- SupZ este majorant punctual
    (h_SupEZ_least_upper_bound : ∀ B, (∀ f, E (Z f) ≤ B) → SupEZ ≤ B) :
    -- SupEZ e cel mai mic majorant
    SupEZ ≤ E SupZ := by

  -- Vrem să demonstrăm că SupEZ ≤ E[SupZ].
  -- Conform definiției 'h_SupEZ_least_upper_bound', este suficient să demonstrăm
  -- că E[SupZ] este un majorant pentru toate valorile E[Z_f].
  apply h_SupEZ_least_upper_bound

  -- Acum trebuie să demonstrăm că pentru ORICE f_0, E[Z_{f_0}] ≤ E[SupZ].
  -- Tactica `intro` "fixează" un element arbitrar, exact ca în textul tezei.
  intro f_0

  -- Pasul 1: Inegalitatea punctuală evidentă
  have h_punctual : ∀ ω, Z f_0 ω ≤ SupZ ω := by
    intro ω
    exact h_SupZ_upper_bound f_0 ω

  -- Pasul 2: Aplicăm monotonia valorii așteptate pe inegalitatea punctuală
  -- Acest pas generează exact E[Z_{f_0}] ≤ E[SupZ], finalizând demonstrația!
  exact E_mono (Z f_0) SupZ h_punctual
