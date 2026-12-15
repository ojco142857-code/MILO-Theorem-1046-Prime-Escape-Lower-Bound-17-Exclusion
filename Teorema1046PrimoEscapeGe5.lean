import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-!
# Teorema #1046 del Índice Maestro de MILO — Extracto puro
## `primo_escape_ge_5` (Sección 8.63 — Vía de escape de primos `p ≡ 1 mod 4`)

En el sector `17 ∣ m_G` con `¬ IsSquare (N_* : ZMod 17)` de la rama `c = 2` del Nivel 3 (`N_3`),
la única vía de escape tras las Secciones 8.61–8.62 corresponde a un primo `p ≡ 1 (mod 4)`
que sea no-residuo cuadrático módulo `17` (`¬ IsSquare (p : ZMod 17)`).
El Teorema `#1046` demuestra incondicionalmente que todo primo de escape satisface `5 ≤ p ∧ p ≠ 17`.

Fuente interna: `FORMAL_N3/ViaEscapePrimos1Mod4_8_63.lean` (L35–L46).
Autor: Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia).
Verificación formal: Lean 4.36.0 + Mathlib, `0 sorry`, `0 sorryAx`, sin `native_decide`.
-/

namespace CuadradosMagicos3x3.Teorema1046

/-- **Teorema #1046 (Sección 8.63) — `primo_escape_ge_5`:**
Todo primo de escape (`Nat.Prime p`, `p % 4 = 1`, `¬ IsSquare (p : ZMod 17)`)
satisface incondicionalmente `5 ≤ p ∧ p ≠ 17`. -/
theorem primo_escape_ge_5
    (p : ℕ) (hp : Nat.Prime p) (hp4 : p % 4 = 1)
    (hnsq : ¬ IsSquare (p : ZMod 17)) :
    5 ≤ p ∧ p ≠ 17 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hge5 : 5 ≤ p := by omega
  have hne17 : p ≠ 17 := by
    intro h
    subst h
    apply hnsq
    exact ⟨0, by decide⟩
  exact ⟨hge5, hne17⟩

#print axioms primo_escape_ge_5

end CuadradosMagicos3x3.Teorema1046
