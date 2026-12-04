import Mathlib
import Statements

/-!
# The bridge: definitions

Import discipline. Every bridge and corollary file imports only Mathlib and `Statements` (the four
GRH `Prop`s from grh-compact, which import only Mathlib). None of them may import `Main` or any
`Lib.*` / `New.*` module of grh-compact: `Main` pulls in `Lib/General/LinearAlgebra/Base.lean`,
whose global instance-priority and `simp` changes leak into every importer and break e.g.
`decide` (see `ErdosGRH/Smoke.lean`). Only `ErdosGRH/Discharged.lean` imports
`Main`. Anything needed from the GRH repository is copied (Apache-2.0), not imported.

Decidability. Every file that writes `if χ = 1 then … else …` opens `Classical`, so all such terms
use the same instance. Do not mix in other `DecidableEq (DirichletCharacter ℂ N)` instances.
-/

noncomputable section

open Complex
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ErdosGRH

/-- `L(s, χ)` if `χ ≠ 1`, and the continuation of `(s - 1) L(s, χ)` if `χ = 1`: an entire function.
Same definition as `New.entireL` (grh `src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean:69`)
and `entireL` (grh-compact `src/Lib/General/NumberTheory/QuadField.lean:31`), restated so that the
bridge imports only Mathlib. -/
def entireL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ N else χ.LFunction

/-- `entireL χ s / s` if `χ = 1`, else `entireL χ s`. Copied from grh
`src/Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth.lean:177` (Apache-2.0). Used only inside
`Growth.lean`, to transport `norm_regularL_le_linear`. -/
def regularL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  entireL χ s / if χ = 1 then s else 1

/-- `∑_{1 ≤ n ≤ y} a n`. -/
def psiSum (a : ℕ → ℂ) (y : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n

/-- `ψ₁(y) = ∑_{1 ≤ n ≤ y} a n (y - n)`, which is `∫₀^y psiSum a`. -/
def psi1 (a : ℕ → ℂ) (y : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n * ((y : ℂ) - n)

/-- Real-coefficient partial sums (monotonicity sandwich). -/
def psiR (b : ℕ → ℝ) (y : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, b n

/-- Real-coefficient once-integrated sums. -/
def psi1R (b : ℕ → ℝ) (y : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, b n * (y - n)

/-- The difference kernel `K(s) = ((x+h)^{s+1} - x^{s+1}) / (h s (s+1))`, which equals
`(1/h) ∫_x^{x+h} u^s / s du`. The difference is taken before the contour shift:
differencing after the shift only gives `x^{3/4}`. -/
def kernel (x h : ℝ) (s : ℂ) : ℂ :=
  (((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / ((h : ℂ) * s * (s + 1))

/-- The analytic input of the engine, with every constant uniform in the modulus.
`a` are the coefficients, `E` an entire function whose logarithmic derivative gives the Dirichlet
series of `a` up to a simple pole at `1` of residue `ρ`, nonvanishing on `re s > 1/2` (this field
is the only place GRH enters), with growth controlled by `M` (`M = 4N` for characters mod `N`)
and an absolute lower bound on the line `re s = 2` (the Borel–Carathéodory centres). -/
structure BridgeInput (a : ℕ → ℂ) (E : ℂ → ℂ) (ρ : ℂ) (M : ℝ) : Prop where
  coeff_le : ∀ n, ‖a n‖ ≤ Λ n
  differentiable : Differentiable ℂ E
  hasSum : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (ρ / (s - 1) - logDeriv E s)
  ne_zero : ∀ s : ℂ, 1 / 2 < s.re → E s ≠ 0
  one_le_M : 1 ≤ M
  growth : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖E s‖ ≤ M * (1 + ‖s‖) ^ 2
  lower : ∀ t : ℝ, 1 / 4 ≤ ‖E (2 + t * I)‖

end ErdosGRH
