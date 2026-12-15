import Teorema1046PrimoEscapeGe5
import Mathlib.Tactic.Linarith

/-!
# Teorema #1046 de MILO — Objetivo Lake verificado, puente de umbrales y Teorema Maestro
## `primo_escape_ge_5` (Sección 8.63)

Complementa el extracto puro `Teorema1046PrimoEscapeGe5.lean` con:
1. `clasificacion_primos_escape_lt_61_1046`: clasificación exhaustiva de todos los primos de escape
   menores que `61` (`p ∈ {5, 29, 37, 41}`), probando la optimalidad exacta de la cota `5 ≤ p`.
2. `puente_salto_umbral_escape_1046`: acoplamiento de `5 ≤ p` con la cota pitagórica `41761 ≤ g1`
   de la Sección 8.63, produciendo el salto algebraico `208805 ≤ g`, `16762603 ≤ N_*` (en `m_0 = 1`)
   y `150863419 ≤ N_*` (en `m_0 = 9`).
3. `necesidad_hipotesis_1046`: contraejemplos exactos probando la necesidad estricta de `p % 4 = 1`
   (`p = 3` es primo con `¬ IsSquare (3 : ZMod 17)` y `3 < 5`), de `¬ IsSquare (p : ZMod 17)`
   (`p = 17` es primo con `17 % 4 = 1` y rompe `p ≠ 17`), y la exclusión de `p = 13` y `p = 53`
   (que son cuadrados módulo `17`: `8^2 ≡ 13`, `6^2 ≡ 53`).
4. `testigos_aritmeticos_1046`: certificación del mínimo óptimo `p = 5` y de los cuatro primeros
   primos de escape `{5, 29, 37, 41}` junto con los umbrales exactos.
5. `teorema_maestro_1046_primo_escape`: conjunción maestra del paquete.
-/

namespace CuadradosMagicos3x3.Teorema1046

private lemma not_sq_mod17_of_rem {n : ℕ}
    (h : n % 17 = 3 ∨ n % 17 = 5 ∨ n % 17 = 6 ∨ n % 17 = 7 ∨
         n % 17 = 10 ∨ n % 17 = 11 ∨ n % 17 = 12 ∨ n % 17 = 14) :
    ¬ IsSquare (n : ZMod 17) := by
  rintro ⟨r, hr⟩
  have hcast : (n : ZMod 17) = ((n % 17 : ℕ) : ZMod 17) := by
    have hdiv : n = 17 * (n / 17) + n % 17 := (Nat.div_add_mod n 17).symm
    have h17 : (17 : ZMod 17) = 0 := by decide
    conv_lhs => rw [hdiv]
    push_cast
    simp [h17]
  rw [hcast] at hr
  have hfin : ∀ a : ZMod 17,
      a * a ≠ 3 ∧ a * a ≠ 5 ∧ a * a ≠ 6 ∧ a * a ≠ 7 ∧
      a * a ≠ 10 ∧ a * a ≠ 11 ∧ a * a ≠ 12 ∧ a * a ≠ 14 := by decide
  have ha := hfin r
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] at hr <;>
    simp only [Nat.cast_ofNat] at hr
  · exact ha.1 hr.symm
  · exact ha.2.1 hr.symm
  · exact ha.2.2.1 hr.symm
  · exact ha.2.2.2.1 hr.symm
  · exact ha.2.2.2.2.1 hr.symm
  · exact ha.2.2.2.2.2.1 hr.symm
  · exact ha.2.2.2.2.2.2.1 hr.symm
  · exact ha.2.2.2.2.2.2.2 hr.symm

/-- Motor 1 (Clasificación exacta `< 61` y optimalidad de `5 ≤ p`):
los únicos primos de escape `< 61` son `5, 29, 37, 41`. -/
theorem clasificacion_primos_escape_lt_61_1046
    (p : ℕ) (hp : Nat.Prime p) (hp4 : p % 4 = 1)
    (hnsq : ¬ IsSquare (p : ZMod 17)) (hlt : p < 61) :
    p = 5 ∨ p = 29 ∨ p = 37 ∨ p = 41 := by
  have h5 := (primo_escape_ge_5 p hp hp4 hnsq).1
  have hcases : p = 5 ∨ p = 9 ∨ p = 13 ∨ p = 17 ∨ p = 21 ∨ p = 25 ∨ p = 29 ∨
      p = 33 ∨ p = 37 ∨ p = 41 ∨ p = 45 ∨ p = 49 ∨ p = 53 ∨ p = 57 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd hp (by decide)
  · exact absurd ⟨(8 : ZMod 17), by decide⟩ hnsq
  · exact absurd ⟨(0 : ZMod 17), by decide⟩ hnsq
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inl rfl)
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd ⟨(6 : ZMod 17), by decide⟩ hnsq
  · exact absurd hp (by decide)

/-- Motor 2 (Puente algebraico con el salto de umbrales de la Sección 8.63):
si un primo de escape `p` multiplica una raíz base `g1 ≥ 41761`, entonces `g = p * g1 ≥ 208805`,
lo que fuerza `16762603 ≤ N_*` en `m_0 = 1` (`g^2 ≤ 2601 N_*`) y `150863419 ≤ N_*` en `m_0 = 9` (`g^2 ≤ 289 N_*`). -/
theorem puente_salto_umbral_escape_1046
    (p g1 g N_star : ℕ)
    (hp : Nat.Prime p) (hp4 : p % 4 = 1) (hnsq : ¬ IsSquare (p : ZMod 17))
    (hg1 : 41761 ≤ g1) (hg : g = p * g1) :
    208805 ≤ g ∧
    (g ^ 2 ≤ 2601 * N_star → 16762603 ≤ N_star) ∧
    (g ^ 2 ≤ 289 * N_star → 150863419 ≤ N_star) := by
  have hp5 : 5 ≤ p := (primo_escape_ge_5 p hp hp4 hnsq).1
  have hg_ge : 208805 ≤ g := by
    rw [hg]
    have h1 : 5 * 41761 ≤ p * g1 := Nat.mul_le_mul hp5 hg1
    omega
  have hg2_ge : 208805 ^ 2 ≤ g ^ 2 := Nat.pow_le_pow_left hg_ge 2
  refine ⟨hg_ge, ?_, ?_⟩
  · intro hm1; omega
  · intro hm9; omega

/-- Motor 3 (Necesidad de hipótesis):
- Sin `p % 4 = 1`: `p = 3` es primo, `¬ IsSquare (3 : ZMod 17)`, y `3 < 5`.
- Sin `¬ IsSquare (p : ZMod 17)`: `p = 17` es primo, `17 % 4 = 1`, y rompe `p ≠ 17`.
- Exclusión de `13` y `53`: ambos son primos `≡ 1 (mod 4)` pero son cuadrados mod `17` (`8^2 ≡ 13`, `6^2 ≡ 53`). -/
theorem necesidad_hipotesis_1046 :
    (Nat.Prime 3 ∧ ¬ IsSquare (3 : ZMod 17) ∧ 3 < 5) ∧
    (Nat.Prime 17 ∧ 17 % 4 = 1 ∧ IsSquare (17 : ZMod 17)) ∧
    (Nat.Prime 13 ∧ 13 % 4 = 1 ∧ IsSquare (13 : ZMod 17)) ∧
    (Nat.Prime 53 ∧ 53 % 4 = 1 ∧ IsSquare (53 : ZMod 17)) := by
  refine ⟨⟨by decide, not_sq_mod17_of_rem (by decide), by decide⟩,
          ⟨by decide, by decide, ⟨0, by decide⟩⟩,
          ⟨by decide, by decide, ⟨8, by decide⟩⟩,
          ⟨by decide, by decide, ⟨6, by decide⟩⟩⟩

/-- Motor 4 (Testigos aritméticos): certificación de los cuatro primeros primos de escape
`5, 29, 37, 41` (con optimalidad en `p = 5`) y de las cotas exactas de salto. -/
theorem testigos_aritmeticos_1046 :
    (Nat.Prime 5 ∧ 5 % 4 = 1 ∧ ¬ IsSquare (5 : ZMod 17)) ∧
    (Nat.Prime 29 ∧ 29 % 4 = 1 ∧ ¬ IsSquare (29 : ZMod 17)) ∧
    (Nat.Prime 37 ∧ 37 % 4 = 1 ∧ ¬ IsSquare (37 : ZMod 17)) ∧
    (Nat.Prime 41 ∧ 41 % 4 = 1 ∧ ¬ IsSquare (41 : ZMod 17)) ∧
    (5 * 41761 = 208805 ∧ 2601 * 16762602 < 208805 ^ 2 ∧ 289 * 150863418 < 208805 ^ 2) := by
  refine ⟨⟨by decide, by decide, not_sq_mod17_of_rem (by decide)⟩,
          ⟨by decide, by decide, not_sq_mod17_of_rem (by decide)⟩,
          ⟨by decide, by decide, not_sq_mod17_of_rem (by decide)⟩,
          ⟨by decide, by decide, not_sq_mod17_of_rem (by decide)⟩,
          by decide⟩

/-- Teorema Maestro del paquete `#1046`: une el Teorema `#1046` (`primo_escape_ge_5`),
la clasificación `< 61`, el puente de salto de umbrales, la necesidad de hipótesis y los testigos. -/
theorem teorema_maestro_1046_primo_escape :
    (∀ p : ℕ, Nat.Prime p → p % 4 = 1 → ¬ IsSquare (p : ZMod 17) → 5 ≤ p ∧ p ≠ 17) ∧
    (∀ p : ℕ, Nat.Prime p → p % 4 = 1 → ¬ IsSquare (p : ZMod 17) → p < 61 →
      p = 5 ∨ p = 29 ∨ p = 37 ∨ p = 41) ∧
    (∀ p g1 g N_star : ℕ, Nat.Prime p → p % 4 = 1 → ¬ IsSquare (p : ZMod 17) →
      41761 ≤ g1 → g = p * g1 →
      208805 ≤ g ∧
      (g ^ 2 ≤ 2601 * N_star → 16762603 ≤ N_star) ∧
      (g ^ 2 ≤ 289 * N_star → 150863419 ≤ N_star)) ∧
    ((Nat.Prime 3 ∧ ¬ IsSquare (3 : ZMod 17) ∧ 3 < 5) ∧
     (Nat.Prime 17 ∧ 17 % 4 = 1 ∧ IsSquare (17 : ZMod 17)) ∧
     (Nat.Prime 13 ∧ 13 % 4 = 1 ∧ IsSquare (13 : ZMod 17)) ∧
     (Nat.Prime 53 ∧ 53 % 4 = 1 ∧ IsSquare (53 : ZMod 17))) ∧
    ((Nat.Prime 5 ∧ 5 % 4 = 1 ∧ ¬ IsSquare (5 : ZMod 17)) ∧
     (Nat.Prime 29 ∧ 29 % 4 = 1 ∧ ¬ IsSquare (29 : ZMod 17)) ∧
     (Nat.Prime 37 ∧ 37 % 4 = 1 ∧ ¬ IsSquare (37 : ZMod 17)) ∧
     (Nat.Prime 41 ∧ 41 % 4 = 1 ∧ ¬ IsSquare (41 : ZMod 17)) ∧
     (5 * 41761 = 208805 ∧ 2601 * 16762602 < 208805 ^ 2 ∧ 289 * 150863418 < 208805 ^ 2)) := by
  exact ⟨primo_escape_ge_5,
         clasificacion_primos_escape_lt_61_1046,
         puente_salto_umbral_escape_1046,
         necesidad_hipotesis_1046,
         testigos_aritmeticos_1046⟩

#print axioms clasificacion_primos_escape_lt_61_1046
#print axioms puente_salto_umbral_escape_1046
#print axioms necesidad_hipotesis_1046
#print axioms testigos_aritmeticos_1046
#print axioms teorema_maestro_1046_primo_escape

end CuadradosMagicos3x3.Teorema1046
