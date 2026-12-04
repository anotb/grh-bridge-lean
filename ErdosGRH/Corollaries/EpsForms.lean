import ErdosGRH.Corollaries.Gaps
import ErdosGRH.Corollaries.Linnik
import ErdosGRH.Corollaries.Aligned

/-!
# ε-precision forms

Prime gaps `≪ X^{1/2+ε}` and least primes `≪ q^{2+ε}` in progressions: the known consequences of
Erdős 687 part iii, here obtained from GRH. Also the aligned theorem at
`x^{1+ε}`, i.e. part iii on the aligned locus. All follow from the `(log)^A` forms via
`log y ≤ (k/ε) y^{ε/k}` (Mathlib `Real.log_le_rpow_div`).
-/

noncomputable section

namespace ErdosGRH

/-- `log^k y ≤ (k/ε)^k y^ε` for `y ≥ 1`. -/
theorem log_pow_le_rpow {y ε : ℝ} (hy : 1 ≤ y) (hε : 0 < ε) (k : ℕ) (hk : 0 < k) :
    Real.log y ^ k ≤ (k / ε) ^ k * y ^ ε := by
  have hy0 : 0 ≤ y := by linarith
  have hεk : 0 < ε / k := by positivity
  have h1 : Real.log y ≤ y ^ (ε / k) / (ε / k) := Real.log_le_rpow_div hy0 hεk
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have h2 : y ^ (ε / k) / (ε / k) = (k / ε) * y ^ (ε / k) := by
    field_simp
  rw [h2] at h1
  calc Real.log y ^ k ≤ ((k / ε) * y ^ (ε / k)) ^ k := pow_le_pow_left₀ hlog0 h1 k
    _ = (k / ε) ^ k * (y ^ (ε / k)) ^ k := by rw [mul_pow]
    _ = (k / ε) ^ k * y ^ ε := by
      rw [← Real.rpow_natCast (y ^ (ε / k)) k, ← Real.rpow_mul hy0]
      congr 2
      field_simp

theorem gaps_eps_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
      ∃ p : ℕ, p.Prime ∧ X < p ∧ (p : ℝ) ≤ X + C * (X : ℝ) ^ (1 / 2 + ε) := by
  intro ε hε
  obtain ⟨C₁, hC₁⟩ := gaps_of_zeta (zetaNonvanishing_of_GRH hGRH)
  set C₂ := max C₁ 0 with hC₂
  have hC₂0 : 0 ≤ C₂ := le_max_right _ _
  have hC₁₂ : C₁ ≤ C₂ := le_max_left _ _
  refine ⟨C₂ * (4 / ε) ^ 4 + 1, fun X hX ↦ ?_⟩
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXε : 0 ≤ (X : ℝ) ^ (1 / 2 + ε) := by positivity
  have hX1 : 1 ≤ (X : ℝ) ^ (1 / 2 + ε) := Real.one_le_rpow hXr (by positivity)
  rcases Nat.lt_or_ge X 2 with hX1' | hX2
  · -- X = 1, p = 2
    have hXeq : X = 1 := by omega
    refine ⟨2, Nat.prime_two, by omega, ?_⟩
    rw [hXeq]
    push_cast
    have : 0 ≤ C₂ * (4 / ε) ^ 4 := by positivity
    rw [Real.one_rpow]
    linarith
  · obtain ⟨p, hp, hXp, hpX⟩ := hC₁ X hX2
    refine ⟨p, hp, hXp, ?_⟩
    have hlog := log_pow_le_rpow hXr hε 4 (by norm_num)
    push_cast at hlog
    have hsq : Real.sqrt X = (X : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hlog0 : 0 ≤ Real.log X ^ 4 := by positivity
    have hsx0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
    have hkey : Real.sqrt X * Real.log X ^ 4 ≤ (4 / ε) ^ 4 * (X : ℝ) ^ (1 / 2 + ε) := by
      calc Real.sqrt X * Real.log X ^ 4 ≤ Real.sqrt X * ((4 / ε) ^ 4 * (X : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_left hlog hsx0
        _ = (4 / ε) ^ 4 * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ ε) := by rw [hsq]; ring
        _ = (4 / ε) ^ 4 * (X : ℝ) ^ (1 / 2 + ε) := by
            rw [← Real.rpow_add (by linarith)]
    have h1 : C₁ * Real.sqrt X * Real.log X ^ 4 ≤ C₂ * (Real.sqrt X * Real.log X ^ 4) := by
      have : 0 ≤ Real.sqrt X * Real.log X ^ 4 := by positivity
      nlinarith
    have h2 : C₂ * (Real.sqrt X * Real.log X ^ 4) ≤ C₂ * ((4 / ε) ^ 4 * (X : ℝ) ^ (1 / 2 + ε)) :=
      mul_le_mul_of_nonneg_left hkey hC₂0
    nlinarith

theorem linnik_eps_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ q b : ℕ, 1 ≤ q → b.Coprime q →
      ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD q] ∧ (p : ℝ) ≤ C * (q : ℝ) ^ (2 + ε) := by
  intro ε hε
  obtain ⟨C₁, hC₁⟩ := linnik_of_GRH_eight hGRH
  set C₂ := max C₁ 0 with hC₂
  have hC₂0 : 0 ≤ C₂ := le_max_right _ _
  have hC₁₂ : C₁ ≤ C₂ := le_max_left _ _
  refine ⟨C₂ * (8 / ε) ^ 8 + 2, fun q b hq hb ↦ ?_⟩
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : 1 ≤ (q : ℝ) ^ (2 + ε) := Real.one_le_rpow hqr (by positivity)
  rcases Nat.lt_or_ge q 2 with hq1' | hq2
  · have hqeq : q = 1 := by omega
    refine ⟨2, Nat.prime_two, ?_, ?_⟩
    · rw [hqeq]
      exact Nat.modEq_one
    · have : 0 ≤ C₂ * (8 / ε) ^ 8 * (q : ℝ) ^ (2 + ε) := by positivity
      push_cast
      nlinarith
  · obtain ⟨p, hp, hpb, hpq⟩ := hC₁ q b hq2 hb
    refine ⟨p, hp, hpb, ?_⟩
    have hlog := log_pow_le_rpow hqr hε 8 (by norm_num)
    push_cast at hlog
    have hq0 : (0 : ℝ) < q := by linarith
    have hkey : (q : ℝ) ^ 2 * Real.log q ^ 8 ≤ (8 / ε) ^ 8 * (q : ℝ) ^ (2 + ε) := by
      calc (q : ℝ) ^ 2 * Real.log q ^ 8 ≤ (q : ℝ) ^ 2 * ((8 / ε) ^ 8 * (q : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = (8 / ε) ^ 8 * ((q : ℝ) ^ (2 : ℝ) * (q : ℝ) ^ ε) := by
            rw [show ((q : ℝ) ^ (2 : ℝ)) = (q : ℝ) ^ (2 : ℕ) by norm_cast]
            ring
        _ = (8 / ε) ^ 8 * (q : ℝ) ^ (2 + ε) := by rw [← Real.rpow_add hq0]
    have h1 : C₁ * (q : ℝ) ^ 2 * Real.log q ^ 8 ≤ C₂ * ((q : ℝ) ^ 2 * Real.log q ^ 8) := by
      have : 0 ≤ (q : ℝ) ^ 2 * Real.log q ^ 8 := by positivity
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left hkey hC₂0
    nlinarith

/-- Part iii of Erdős 687 on the aligned locus. -/
theorem aligned_cover_eps_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ (x D B y : ℕ) (a : ℕ → ℕ), 2 ≤ x → 1 ≤ D → B.Coprime D →
      Aligned a D B x → D * y + B ≤ x ^ 2 →
      (∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ ¬ p ∣ D ∧ m ≡ a p [MOD p]) →
      (y : ℝ) ≤ C * (x : ℝ) ^ (1 + ε) := by
  intro ε hε
  obtain ⟨C₁, hC₁⟩ := aligned_cover_le_of_GRH_four hGRH
  set C₂ := max C₁ 0 with hC₂
  have hC₂0 : 0 ≤ C₂ := le_max_right _ _
  have hC₁₂ : C₁ ≤ C₂ := le_max_left _ _
  refine ⟨C₂ * (4 / ε) ^ 4, fun x D B y a hx hD hB hal hDy hcov ↦ ?_⟩
  have h := hC₁ x D B y a hx hD hB hal hDy hcov
  have hxr : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog := log_pow_le_rpow hxr hε 4 (by norm_num)
  push_cast at hlog
  have hkey : (x : ℝ) * Real.log x ^ 4 ≤ (4 / ε) ^ 4 * (x : ℝ) ^ (1 + ε) := by
    calc (x : ℝ) * Real.log x ^ 4 ≤ (x : ℝ) * ((4 / ε) ^ 4 * (x : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_left hlog hx0.le
      _ = (4 / ε) ^ 4 * ((x : ℝ) ^ (1 : ℝ) * (x : ℝ) ^ ε) := by rw [Real.rpow_one]; ring
      _ = (4 / ε) ^ 4 * (x : ℝ) ^ (1 + ε) := by rw [← Real.rpow_add hx0]
  have h1 : C₁ * x * Real.log x ^ 4 ≤ C₂ * ((x : ℝ) * Real.log x ^ 4) := by
    have : 0 ≤ (x : ℝ) * Real.log x ^ 4 := by positivity
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left hkey hC₂0
  nlinarith

end ErdosGRH
