import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
  From Chapter 2, Section 2.3 of the thesis:
  "Teorema 2.3.1 Inegalitatea lui Markov"
-/

-- Axiomatizăm spațiul de probabilitate și operatorul de valoare așteptată
axiom Ω : Type
axiom P : (Ω → Prop) → ℝ
axiom E : (Ω → ℝ) → ℝ

-- Axiomatizăm proprietățile valorii așteptate (Monotonie și Înmulțirea cu o constantă)
axiom E_mono : ∀ X Y, (∀ ω, X ω ≥ Y ω) → E X ≥ E Y
axiom E_cmul : ∀ (c : ℝ) X, E (fun ω => c * X ω) = c * E X

-- Definim funcția indicator (1_A) și proprietățile ei fundamentale
axiom I : (Ω → Prop) → (Ω → ℝ)
axiom I_true : ∀ A ω, A ω → I A ω = 1
axiom I_false : ∀ A ω, ¬(A ω) → I A ω = 0

-- Valoarea așteptată a unei funcții indicator este chiar probabilitatea evenimentului
axiom E_indicator : ∀ A, E (I A) = P A


-- Teorema 2.3.1: Inegalitatea lui Markov
theorem markov_inequality (X : Ω → ℝ) (a : ℝ)
    (hX_nonneg : ∀ ω, X ω ≥ 0) (ha_pos : a > 0) :
    P (fun ω => X ω ≥ a) ≤ E X / a := by

  -- Definim evenimentul A = {X ≥ a}
  let A := fun ω => X ω ≥ a

  -- Pasul 1: Demonstrăm inegalitatea punctuală X ≥ a * 1_A
  have h_punctual : ∀ ω, X ω ≥ a * I A ω := by
    intro ω
    -- Tactică `by_cases` împarte demonstrația în două ramuri: A este adevărat sau A este fals
    by_cases h : A ω
    · -- Cazul 1: X(ω) ≥ a (evenimentul A este adevărat)
      -- Înlocuim indicatorul cu 1
      rw [I_true A ω h]
      -- Inegalitatea devine X(ω) ≥ a * 1. Știm deja că X(ω) ≥ a din ipoteza `h`.
      linarith
    · -- Cazul 2: X(ω) < a (evenimentul A este fals)
      -- Înlocuim indicatorul cu 0
      rw [I_false A ω h]
      -- Inegalitatea devine X(ω) ≥ a * 0 = 0. Știm că X ≥ 0 din ipoteza `hX_nonneg`.
      have hx := hX_nonneg ω
      linarith

  -- Pasul 2: Aplicăm monotonia valorii așteptate pe inegalitatea punctuală
  have h_E : E X ≥ E (fun ω => a * I A ω) := E_mono X (fun ω => a * I A ω) h_punctual

  -- Pasul 3: Scoatem constanta 'a' în afara valorii așteptate
  rw [E_cmul] at h_E

  -- Pasul 4: Înlocuim E[1_A] cu P(A)
  rw [E_indicator] at h_E

  -- În acest punct avem: E[X] ≥ a * P(A).
  -- Reordonăm termenii pentru a pregăti împărțirea.
  have h_final : P A * a ≤ E X := by linarith

  -- Pasul 5: Împărțim prin 'a' (folosind teorema le_div_iff₀ care necesită a > 0)
  exact (le_div_iff₀ ha_pos).mpr h_final
