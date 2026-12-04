import Main
import ErdosGRH.Corollaries.EpsForms

/-!
# Discharging GRH with the Alpöge/Claude proof

The only library file that imports `Main` (grh-compact `src/Main.lean`), apart from the smoke
test `SmokeFinal`. Keep it this thin: `Main`'s import cone changes global instances and `simp`
sets. If restating a type fails here because an instance elaborates differently under `Main`,
state it as `type_of% (foo hGRH)` instead.
Acceptance: `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace ErdosGRH

theorem psi_AP_unconditional :
    ∃ C A : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n)
          - x / (q.totient : ℝ)| ≤ C * Real.sqrt x * Real.log (q * x) ^ A :=
  psi_AP_of_GRH LFunction_ne_zero_of_half_lt_re

theorem gaps_unconditional :
    ∃ C A : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∃ p : ℕ, p.Prime ∧ X < p ∧ (p : ℝ) ≤ X + C * Real.sqrt X * Real.log X ^ A :=
  gaps_of_RH riemannHypothesis

theorem linnik_unconditional :
    ∃ C A : ℝ, ∀ q b : ℕ, 2 ≤ q → b.Coprime q →
      ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD q] ∧ (p : ℝ) ≤ C * (q : ℝ) ^ 2 * Real.log q ^ A :=
  linnik_of_GRH LFunction_ne_zero_of_half_lt_re

theorem aligned_cover_unconditional :
    ∃ C A : ℝ, ∀ (x D B y : ℕ) (a : ℕ → ℕ), 2 ≤ x → 1 ≤ D → B.Coprime D →
      Aligned a D B x → D * y + B ≤ x ^ 2 →
      (∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ ¬ p ∣ D ∧ m ≡ a p [MOD p]) →
      (y : ℝ) ≤ C * x * Real.log x ^ A :=
  aligned_cover_le_of_GRH LFunction_ne_zero_of_half_lt_re

theorem aligned_cover_eps_unconditional :
    ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ (x D B y : ℕ) (a : ℕ → ℕ), 2 ≤ x → 1 ≤ D → B.Coprime D →
      Aligned a D B x → D * y + B ≤ x ^ 2 →
      (∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ ¬ p ∣ D ∧ m ≡ a p [MOD p]) →
      (y : ℝ) ≤ C * (x : ℝ) ^ (1 + ε) :=
  aligned_cover_eps_of_GRH LFunction_ne_zero_of_half_lt_re

/-- Prime gaps `≪ X^{1/2+ε}`. -/
theorem gaps_eps_unconditional :
    ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
      ∃ p : ℕ, p.Prime ∧ X < p ∧ (p : ℝ) ≤ X + C * (X : ℝ) ^ (1 / 2 + ε) :=
  gaps_eps_of_GRH LFunction_ne_zero_of_half_lt_re

/-- The least prime `≡ b (mod q)` is `≪ q^{2+ε}`. -/
theorem linnik_eps_unconditional :
    ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ q b : ℕ, 1 ≤ q → b.Coprime q →
      ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD q] ∧ (p : ℝ) ≤ C * (q : ℝ) ^ (2 + ε) :=
  linnik_eps_of_GRH LFunction_ne_zero_of_half_lt_re

/-! Fixed exponents: the forms above with `A` instantiated as in the proofs. -/

theorem psi_AP_four_unconditional :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n)
          - x / (q.totient : ℝ)| ≤ C * Real.sqrt x * Real.log ((q : ℝ) * x) ^ 4 :=
  psi_AP_of_GRH_four LFunction_ne_zero_of_half_lt_re

theorem gaps_four_unconditional :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∃ p : ℕ, p.Prime ∧ X < p ∧ (p : ℝ) ≤ X + C * Real.sqrt X * Real.log X ^ 4 :=
  gaps_of_zeta (zetaNonvanishing_of_RH riemannHypothesis)

theorem linnik_eight_unconditional :
    ∃ C : ℝ, ∀ q b : ℕ, 2 ≤ q → b.Coprime q →
      ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD q] ∧ (p : ℝ) ≤ C * (q : ℝ) ^ 2 * Real.log q ^ 8 :=
  linnik_of_GRH_eight LFunction_ne_zero_of_half_lt_re

theorem aligned_cover_four_unconditional :
    ∃ C : ℝ, ∀ (x D B y : ℕ) (a : ℕ → ℕ), 2 ≤ x → 1 ≤ D → B.Coprime D →
      Aligned a D B x → D * y + B ≤ x ^ 2 →
      (∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ ¬ p ∣ D ∧ m ≡ a p [MOD p]) →
      (y : ℝ) ≤ C * x * Real.log x ^ 4 :=
  aligned_cover_le_of_GRH_four LFunction_ne_zero_of_half_lt_re

end ErdosGRH

#print axioms ErdosGRH.psi_AP_unconditional
#print axioms ErdosGRH.gaps_unconditional
#print axioms ErdosGRH.linnik_unconditional
#print axioms ErdosGRH.aligned_cover_unconditional
#print axioms ErdosGRH.aligned_cover_eps_unconditional
#print axioms ErdosGRH.gaps_eps_unconditional
#print axioms ErdosGRH.linnik_eps_unconditional
#print axioms ErdosGRH.psi_AP_four_unconditional
#print axioms ErdosGRH.gaps_four_unconditional
#print axioms ErdosGRH.linnik_eight_unconditional
#print axioms ErdosGRH.aligned_cover_four_unconditional
