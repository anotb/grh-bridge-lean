import Main
import ErdosGRH.Smoke

/-! Smoke test, part 2: discharge the GRH/RH hypotheses with the proved theorems from
`grh-compact/src/Main.lean`. Keep files that import `Main` this thin (see `ErdosGRH.Smoke`). -/

namespace ErdosGRH.Smoke

theorem LFunction_ofReal_ne_zero' {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {σ : ℝ} (hσ : 1 / 2 < σ) : χ.LFunction σ ≠ 0 :=
  LFunction_ofReal_ne_zero LFunction_ne_zero_of_half_lt_re hχ hσ

theorem LFunction_χ4_ne_zero' {s : ℂ} (hs : 1 / 2 < s.re) : χ4.LFunction s ≠ 0 :=
  LFunction_χ4_ne_zero LFunction_ne_zero_of_half_lt_re hs

theorem riemannZeta_ne_zero_of_half_lt_re' {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s ≠ 1) :
    riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_half_lt_re riemannZeta_eq_zero_re hs h1

end ErdosGRH.Smoke
