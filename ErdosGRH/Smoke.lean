import Statements

/-! Smoke test, part 1: corollaries of GRH taken as a hypothesis.
This file imports only `Statements` (which imports only Mathlib), not `Main`: `Main` pulls in
`Lib/General/LinearAlgebra/Base.lean`, whose global instance-priority and simp changes
(classical `DecidableEq` above the computable instances, etc.) leak into every importer and break
e.g. `decide`. The hypotheses are discharged in `ErdosGRH.SmokeFinal`. -/

namespace ErdosGRH.Smoke

/-- GRH for one nonprincipal character: no zeros with `1/2 < re s` (real characters included). -/
theorem LFunction_ne_zero_of_ne_one (hGRH : DirichletLNonvanishingRightOfHalf)
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) : χ.LFunction s ≠ 0 :=
  hGRH N χ s hs (Or.inl hχ)

/-- No exceptional (Siegel) zero: `L(σ, χ) ≠ 0` for real `σ > 1/2` and every `χ ≠ 1`. -/
theorem LFunction_ofReal_ne_zero (hGRH : DirichletLNonvanishingRightOfHalf)
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {σ : ℝ} (hσ : 1 / 2 < σ) : χ.LFunction σ ≠ 0 :=
  LFunction_ne_zero_of_ne_one hGRH hχ (by simpa using hσ)

/-- The nonprincipal real character mod 4, as a complex Dirichlet character. -/
noncomputable def χ4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

theorem χ4_ne_one : χ4 ≠ 1 := by
  intro h
  have h3 := congrArg (fun ψ : DirichletCharacter ℂ 4 ↦ ψ 3) h
  have hu : IsUnit (3 : ZMod 4) := by decide
  have hv : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  simp only [χ4, MulChar.ringHomComp_apply, MulChar.one_apply hu, hv] at h3
  norm_num at h3

/-- Concrete instance: `L(s, χ₄) ≠ 0` for `1/2 < re s` (in particular on the real segment `(1/2, 1]`). -/
theorem LFunction_χ4_ne_zero (hGRH : DirichletLNonvanishingRightOfHalf)
    {s : ℂ} (hs : 1 / 2 < s.re) : χ4.LFunction s ≠ 0 :=
  LFunction_ne_zero_of_ne_one hGRH χ4_ne_one hs

/-- RH, as a usable statement: `ζ(s) ≠ 0` for `1/2 < re s`, `s ≠ 1`. -/
theorem riemannZeta_ne_zero_of_half_lt_re (hRH : RiemannZetaZerosOnLine)
    {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro h
  have hnt : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    rw [this] at hs
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have := hRH s h hnt h1
  linarith

end ErdosGRH.Smoke
