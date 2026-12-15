# Teorema #1046 de MILO — Cota Inferior Óptima y Exclusión de $p = 17$ para Primos de Escape
# MILO Theorem #1046 — Sharp Lower Bound and Exclusion of $p = 17$ for Escape Primes

**Autor / Author:** Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia — https://cuadradosmagicos3x3.com/)  
**Identificador Lean 4:** `CuadradosMagicos3x3.Teorema1046.primo_escape_ge_5`  
**Fuente interna / Internal source:** `FORMAL_N3/ViaEscapePrimos1Mod4_8_63.lean` (L35–L46, Sección 8.63)  
**Verificación formal / Formal verification:** Lean `4.36.0` + Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), `EXIT_CODE_PURO = 0`, `EXIT_CODE_VERIFICADO = 0`, `0 sorry`, `0 sorryAx`, sin `native_decide`, solo axiomas estándar (`[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]`).

---

## Español

### Resumen científico
En el problema abierto del cuadrado mágico de cuadrados perfectos $3 \times 3$ en el dominio estrictamente positivo ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, 8 sumas mágicas iguales a $3E$, primitividad), los Niveles 1 y 2 ($\omega(E) \le 2$) están cerrados incondicionalmente. En el Nivel 3 ($N_3$, $E = p^{2a} q^{2b} r^{2c}$), el sector $17 \mid m_G$ con $\neg \mathrm{IsSquare}(N_* \bmod 17)$ de la rama $c = 2$ reduce su vía de escape a un primo $p \equiv 1 \pmod 4$ que sea no-residuo cuadrático módulo $17$.

El **Teorema `#1046`** (`primo_escape_ge_5`) demuestra incondicionalmente:
$$\mathrm{Nat.Prime}(p) \;\land\; p \equiv 1 \pmod 4 \;\land\; \neg \mathrm{IsSquare}(p : \mathbb{Z}/17\mathbb{Z}) \;\Longrightarrow\; 5 \le p \;\land\; p \neq 17.$$

El paquete incluye la clasificación exacta de primos de escape $< 61$ ($\{5, 29, 37, 41\}$, acreditando la optimalidad en $p = 5$), el puente algebraico de salto de umbrales ($g \ge 208\,805$, $N_* \ge 16\,762\,603$ en $m_0 = 1$ y $N_* \ge 150\,863\,419$ en $m_0 = 9$), contraejemplos de necesidad ($p = 3$ y $p = 17$) y testigos exactos.

### Delimitación honesta del alcance
El Teorema `#1046` y sus motores estructurales quedan certificados incondicionalmente en Lean 4.36.0 + Mathlib. **El cierre global del sector $17 \mid m_G$, el cierre global de Nivel 3 ($N_3$) y el problema general $9/9$ con $\omega(E) \ge 4$ permanecen abiertos.**

---

## English

### Scientific Summary
In the open $3 \times 3$ magic square of squares problem in the strictly positive domain ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, 8 magic sums equal to $3E$, primitivity), Levels 1 and 2 ($\omega(E) \le 2$) are unconditionally closed in MILO. At Level 3 ($N_3$, $E = p^{2a} q^{2b} r^{2c}$), the sector $17 \mid m_G$ with $\neg \mathrm{IsSquare}(N_* \bmod 17)$ in branch $c = 2$ reduces its escape route to a prime $p \equiv 1 \pmod 4$ that is a quadratic non-residue modulo $17$.

**Theorem `#1046`** (`primo_escape_ge_5`) proves unconditionally that $5 \le p$ and $p \neq 17$. The package also certifies the exact classification of escape primes $< 61$ ($\{5, 29, 37, 41\}$, proving sharpness at $p = 5$), the algebraic threshold-jump bridge ($g \ge 208\,805$, $N_* \ge 16\,762\,603$ for $m_0 = 1$, $N_* \ge 150\,863\,419$ for $m_0 = 9$), sharpness counterexamples ($p = 3$, $p = 17$), and exact arithmetic witnesses.

### Honest Scope
Theorem `#1046` and its structural engines are unconditionally certified in Lean 4.36.0 + Mathlib. **Global closure of the $17 \mid m_G$ sector, Level 3 ($N_3$), and the general $9/9$ problem ($\omega(E) \ge 4$) remain open.**

---

## Contenido del paquete (12 archivos / 12 files)
1. `Articulo_Cientifico_Teorema_1046.pdf` y `Articulo_Cientifico_Teorema_1046.tex`
2. `Demostracion_Completa_Teorema_1046.pdf` y `Demostracion_Completa_Teorema_1046.tex`
3. `README.md`
4. `Teorema1046PrimoEscapeGe5.lean` (extracto puro del Teorema `#1046`)
5. `Teorema1046PrimoEscapeGe5Verificado.lean` (clasificación $< 61$, puente de umbrales, necesidad, testigos y Teorema Maestro)
6. `VERIFICACION_FINAL_LEAN.txt` y `verificacion_lean_registro.txt`
7. `lakefile.lean`, `lake-manifest.json` y `lean-toolchain`
