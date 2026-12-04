import ErdosGRH.Bridge.PsiAP

/-!
# Least prime in a progression: `p ≪ q² (log q)^8` under GRH

Take `x = s²` with `s = B⁸ q (log q)⁴` (so `x = B¹⁶ q² (log q)⁸`, `√x = s`, `x/q = s B⁸ (log q)⁴`),
where `B = 35⁴ C + 300` depends only on the bridge constant. Then `log(qx) ≤ 35 B log q` and the
main term `x/φ(q) ≥ x/q` beats `C √x log⁴(qx) + 2 √x log x`, uniformly in `q ≥ 2`.
-/

noncomputable section

open scoped ArithmeticFunction.vonMangoldt

namespace ErdosGRH

/-- Prime powers contribute at most `ψ(x) - θ(x) ≤ 2√x log x`, so a larger residue-class sum
contains a prime. -/
theorem exists_prime_eq_mod_of_lt {q : ℕ} [NeZero q] {a : ZMod q} {x : ℝ} (hx : 1 ≤ x)
    (h : 2 * Real.sqrt x * Real.log x <
      psiR (ArithmeticFunction.vonMangoldt.residueClass a) x) :
    ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧ (p : ℝ) ≤ x := by
  by_contra hcon
  push Not at hcon
  have hx0 : 0 < x := by linarith
  have hle : psiR (ArithmeticFunction.vonMangoldt.residueClass a) x ≤
      Chebyshev.psi x - Chebyshev.theta x := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter]
    unfold psiR
    have hset : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := rfl
    rw [hset]
    refine Finset.sum_le_sum (fun n hn ↦ ?_)
    simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply,
      Set.mem_ofPred_eq]
    by_cases h1 : (n : ZMod q) = a
    · by_cases h2 : n.Prime
      · exfalso
        have hnx : (n : ℝ) ≤ x := by
          rw [Finset.mem_Ioc] at hn
          exact (Nat.le_floor_iff hx0.le).1 hn.2
        have := hcon n h2 h1
        linarith
      · simp [h1, h2]
    · by_cases h2 : n.Prime
      · simp [h1, h2]
      · simp [h1, h2, ArithmeticFunction.vonMangoldt_nonneg]
  have hpt := Chebyshev.psi_sub_theta_le hx
  linarith

/-- Explicit exponent. -/
theorem linnik_of_GRH_eight (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∃ C : ℝ, ∀ q b : ℕ, 2 ≤ q → b.Coprime q →
      ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD q] ∧ (p : ℝ) ≤ C * (q : ℝ) ^ 2 * Real.log q ^ 8 := by
  obtain ⟨C₁, hC₁⟩ := psi_AP_of_GRH_four hGRH
  set C₂ := max C₁ 0 with hC₂
  have hC₂0 : 0 ≤ C₂ := le_max_right _ _
  have hC₁₂ : C₁ ≤ C₂ := le_max_left _ _
  set B : ℝ := C₂ * 35 ^ 4 + 300 with hB
  refine ⟨B ^ 16, fun q b hq hb ↦ ?_⟩
  have : NeZero q := ⟨by omega⟩
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set L := Real.log q with hL
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL69 : 0.69 ≤ L := by
    have := Real.log_le_log (by norm_num) hq2
    linarith
  have hLq : L ≤ q := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hB300 : 300 ≤ B := by
    have : 0 ≤ C₂ * 35 ^ 4 := by positivity
    linarith
  have hB1 : 1 ≤ B := by linarith
  have hB4 : B ≤ B ^ 4 := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ 4 := pow_le_pow_right₀ hB1 (by norm_num)
  set s : ℝ := B ^ 8 * q * L ^ 4 with hs
  have hL4 : 0.22 ≤ L ^ 4 := by
    have h2 : (0.69 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL69 4
    norm_num at h2 ⊢
    linarith
  have hB8 : 300 ≤ B ^ 8 := by
    calc (300 : ℝ) ≤ B := hB300
      _ = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ 8 := pow_le_pow_right₀ hB1 (by norm_num)
  have hs2 : 2 ≤ s := by
    have h1 : 300 * 2 ≤ B ^ 8 * q := mul_le_mul hB8 hq2 (by norm_num) (by positivity)
    have h2 : (300 * 2) * 0.22 ≤ B ^ 8 * q * L ^ 4 :=
      mul_le_mul h1 hL4 (by norm_num) (by positivity)
    rw [hs]
    norm_num at h2
    linarith
  have hs0 : 0 < s := by linarith
  set x : ℝ := s ^ 2 with hx
  have hsx : Real.sqrt x = s := Real.sqrt_sq hs0.le
  have hx2 : 2 ≤ x := by
    have := mul_le_mul hs2 hs2 (by norm_num) hs0.le
    rw [hx, sq]
    linarith
  have hx0 : 0 < x := by linarith
  have hxC : x = B ^ 16 * q ^ 2 * L ^ 8 := by rw [hx, hs]; ring
  have ha : IsUnit (b : ZMod q) := (ZMod.isUnit_iff_coprime b q).2 hb
  have hAP := hC₁ q (b : ZMod q) ha x hx2
  set Lqx := Real.log ((q : ℝ) * x) with hLqx
  have hqx1 : 1 ≤ (q : ℝ) * x := by
    have := mul_le_mul hq2 hx2 (by norm_num) (by positivity)
    linarith
  have hLqx0 : 0 ≤ Lqx := Real.log_nonneg hqx1
  have hLqxB : Lqx ≤ 35 * B * L := by
    have h1 : (q : ℝ) * x ≤ B ^ 16 * (q : ℝ) ^ 11 := by
      rw [hxC]
      have hL8 : L ^ 8 ≤ (q : ℝ) ^ 8 := pow_le_pow_left₀ (by linarith) hLq 8
      have e1 : (q : ℝ) * (B ^ 16 * q ^ 2 * L ^ 8) = B ^ 16 * q ^ 3 * L ^ 8 := by ring
      have e2 : B ^ 16 * (q : ℝ) ^ 11 = B ^ 16 * q ^ 3 * q ^ 8 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left hL8 (by positivity)
    have h2 : Real.log (B ^ 16 * (q : ℝ) ^ 11) = 16 * Real.log B + 11 * L := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      ring
    have h3 : Real.log B ≤ B := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h4 : Lqx ≤ 16 * Real.log B + 11 * L := by
      rw [← h2]
      exact Real.log_le_log (by positivity) h1
    have h5 : B * 16 ≤ B * (24 * L) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h6 : 11 * L * 1 ≤ 11 * L * B :=
      mul_le_mul_of_nonneg_left hB1 (by linarith)
    linarith
  have hlogx : Real.log x ≤ 35 * B * L :=
    (Real.log_le_log hx0 (le_mul_of_one_le_left hx0.le (by linarith))).trans hLqxB
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  -- lower bound for the residue-class sum
  set ψa := psiR (ArithmeticFunction.vonMangoldt.residueClass (b : ZMod q)) x with hψa
  have hAP' := (abs_le.1 hAP).1
  have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hφpos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have hxφ : x / q ≤ x / q.totient := div_le_div_of_nonneg_left hx0.le hφpos hφq
  have hxq : x / q = s * (B ^ 8 * L ^ 4) := by
    rw [hx, hs]
    field_simp
  have hLqx4 : Lqx ^ 4 ≤ (35 * B * L) ^ 4 := pow_le_pow_left₀ hLqx0 hLqxB 4
  have hErr : C₁ * Real.sqrt x * Lqx ^ 4 ≤ s * (C₂ * (35 * B * L) ^ 4) := by
    rw [hsx]
    have h1 : C₁ * s * Lqx ^ 4 ≤ C₂ * s * Lqx ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁₂ hs0.le) (by positivity)
    have h2 : C₂ * s * Lqx ^ 4 ≤ C₂ * s * (35 * B * L) ^ 4 :=
      mul_le_mul_of_nonneg_left hLqx4 (by positivity)
    linarith
  have hlow : s * (B ^ 8 * L ^ 4) - s * (C₂ * (35 * B * L) ^ 4) ≤ ψa := by
    have : ψa - x / q.totient ≥ -(C₁ * Real.sqrt x * Lqx ^ 4) := by
      have := hAP'
      unfold psiR at hψa
      rw [hψa]
      linarith
    linarith
  -- the key polynomial inequality
  have hBC : 300 ≤ B ^ 4 - C₂ * 35 ^ 4 := by linarith
  have hB3 : 1 ≤ B ^ 3 := one_le_pow₀ hB1
  have hL3 : 0.32 ≤ L ^ 3 := by
    have h2 : (0.69 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL69 3
    norm_num at h2 ⊢
    linarith
  have hprod : 96 ≤ B ^ 3 * L ^ 3 * (B ^ 4 - C₂ * 35 ^ 4) := by
    have h1 : 1 * 0.32 ≤ B ^ 3 * L ^ 3 := mul_le_mul hB3 hL3 (by norm_num) (by positivity)
    have h2 : (1 * 0.32) * 300 ≤ B ^ 3 * L ^ 3 * (B ^ 4 - C₂ * 35 ^ 4) :=
      mul_le_mul h1 hBC (by norm_num) (by positivity)
    norm_num at h2
    linarith
  have hBL : 0 < B * L := by positivity
  have hkey : 2 * s * (35 * B * L) < s * (B ^ 8 * L ^ 4) - s * (C₂ * (35 * B * L) ^ 4) := by
    have e : s * (B ^ 8 * L ^ 4) - s * (C₂ * (35 * B * L) ^ 4) - 2 * s * (35 * B * L) =
        s * (B * L) * (B ^ 3 * L ^ 3 * (B ^ 4 - C₂ * 35 ^ 4) - 70) := by ring
    have hpos : 0 < s * (B * L) * (B ^ 3 * L ^ 3 * (B ^ 4 - C₂ * 35 ^ 4) - 70) := by
      have : 0 < B ^ 3 * L ^ 3 * (B ^ 4 - C₂ * 35 ^ 4) - 70 := by linarith
      positivity
    linarith
  have hmain : 2 * Real.sqrt x * Real.log x < ψa := by
    rw [hsx]
    have : 2 * s * Real.log x ≤ 2 * s * (35 * B * L) :=
      mul_le_mul_of_nonneg_left hlogx (by positivity)
    linarith
  obtain ⟨p, hp, hpb, hpx⟩ := exists_prime_eq_mod_of_lt (q := q) (a := (b : ZMod q))
    (by linarith) hmain
  refine ⟨p, hp, (ZMod.natCast_eq_natCast_iff p b q).1 hpb, ?_⟩
  rw [hxC] at hpx
  exact hpx

/-- Least prime in a progression under GRH (proved with `A = 8`, see `linnik_of_GRH_eight`). -/
theorem linnik_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∃ C A : ℝ, ∀ q b : ℕ, 2 ≤ q → b.Coprime q →
      ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD q] ∧ (p : ℝ) ≤ C * (q : ℝ) ^ 2 * Real.log q ^ A := by
  obtain ⟨C, hC⟩ := linnik_of_GRH_eight hGRH
  refine ⟨C, 8, fun q b hq hb ↦ ?_⟩
  obtain ⟨p, hp, h1, h2⟩ := hC q b hq hb
  refine ⟨p, hp, h1, ?_⟩
  have e : Real.log q ^ (8 : ℝ) = Real.log q ^ (8 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [e]
  exact h2

end ErdosGRH
