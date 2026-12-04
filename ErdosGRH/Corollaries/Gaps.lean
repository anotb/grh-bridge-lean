import ErdosGRH.Bridge.Zeta

/-!
# Prime gaps from `ζ(s) ≠ 0` on `re s > 1/2`

`θ(X + H) - θ(X) ≥ H - C√(2X) log⁴(2X)·(const) - 2√(2X) log(2X) > 0` for `H = C'√X log⁴ X` when
`H < X`; when `H ≥ X`, Bertrand.
-/

noncomputable section

namespace ErdosGRH

/-- A positive increment of `θ` forces a prime. -/
theorem exists_prime_of_theta_lt {X : ℕ} {Y : ℝ} (hXY : (X : ℝ) ≤ Y)
    (h : Chebyshev.theta X < Chebyshev.theta Y) :
    ∃ p : ℕ, p.Prime ∧ X < p ∧ (p : ℝ) ≤ Y := by
  by_contra hcon
  push Not at hcon
  have hY0 : 0 ≤ Y := le_trans (Nat.cast_nonneg X) hXY
  have heq : Chebyshev.theta Y = Chebyshev.theta X := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hp0, hpY⟩, hp⟩
      refine ⟨⟨hp0, ?_⟩, hp⟩
      by_contra hXp
      push Not at hXp
      have h1 := hcon p hp hXp
      have h2 : (p : ℝ) ≤ Y := (Nat.le_floor_iff hY0).1 hpY
      linarith
    · rintro ⟨⟨hp0, hpX⟩, hp⟩
      exact ⟨⟨hp0, hpX.trans (Nat.le_floor hXY)⟩, hp⟩
  rw [heq] at h
  exact lt_irrefl _ h

theorem gaps_of_zeta (hζ : ZetaNonvanishingRightOfHalf) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∃ p : ℕ, p.Prime ∧ X < p ∧ (p : ℝ) ≤ X + C * Real.sqrt X * Real.log X ^ 4 := by
  obtain ⟨C₁, hC₁⟩ := chebyshev_psi_of_zeta hζ
  set C₂ := max C₁ 0 with hC₂
  have hC₂0 : 0 ≤ C₂ := le_max_right _ _
  have hC₁₂ : C₁ ≤ C₂ := le_max_left _ _
  refine ⟨33 * C₂ + 33, fun X hX ↦ ?_⟩
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by linarith
  set x : ℝ := (X : ℝ) with hx_def
  set L := Real.log x with hL
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL0 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hx
  have hLpos : 0 < L := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hL4 : 0 < L ^ 4 := pow_pos hLpos 4
  set H := (33 * C₂ + 33) * Real.sqrt x * L ^ 4 with hH
  have hH0 : 0 ≤ H := by positivity
  by_cases hHx : x ≤ H
  · obtain ⟨p, hp, hXp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul X (by omega)
    refine ⟨p, hp, hXp, ?_⟩
    have : (p : ℝ) ≤ 2 * x := by rw [hx_def]; exact_mod_cast hp2
    linarith
  · push Not at hHx
    set Y := x + H with hY
    have hY2 : Y ≤ 2 * x := by linarith
    have hYx : x ≤ Y := by linarith
    have hY2' : 2 ≤ Y := by linarith
    have hY0 : 0 < Y := by linarith
    refine exists_prime_of_theta_lt (X := X) (Y := Y) hYx ?_ |>.imp fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2⟩
    -- bounds on √Y and log Y
    have hsY : Real.sqrt Y ≤ 2 * Real.sqrt x := by
      calc Real.sqrt Y ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt x := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    have hlogY0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
    have hlogY : Real.log Y ≤ 2 * L := by
      have e : 2 * L = Real.log (x ^ 2) := by rw [Real.log_pow, hL]; norm_num
      rw [e]
      exact Real.log_le_log hY0 (by nlinarith)
    have hlogY4 : Real.log Y ^ 4 ≤ 16 * L ^ 4 := by
      calc Real.log Y ^ 4 ≤ (2 * L) ^ 4 := pow_le_pow_left₀ hlogY0 hlogY 4
        _ = 16 * L ^ 4 := by ring
    have hL3 : 1 / 4 ≤ L ^ 3 := by
      have : (0.69 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      norm_num at this ⊢
      linarith
    have hLL4 : L ≤ 4 * L ^ 4 := by nlinarith
    -- the Chebyshev inputs
    have hpY := abs_le.1 (hC₁ Y hY2')
    have hpx := abs_le.1 (hC₁ x hx)
    have hθY := Chebyshev.psi_sub_theta_le (by linarith : (1 : ℝ) ≤ Y)
    have hθx := Chebyshev.theta_le_psi x
    have hE1 : C₁ * Real.sqrt Y * Real.log Y ^ 4 ≤ 32 * C₂ * Real.sqrt x * L ^ 4 := by
      have h1 : C₁ * Real.sqrt Y * Real.log Y ^ 4 ≤ C₂ * Real.sqrt Y * Real.log Y ^ 4 := by
        have : 0 ≤ Real.sqrt Y * Real.log Y ^ 4 := by positivity
        nlinarith
      have h2 : Real.sqrt Y * Real.log Y ^ 4 ≤ (2 * Real.sqrt x) * (16 * L ^ 4) :=
        mul_le_mul hsY hlogY4 (by positivity) (by positivity)
      nlinarith
    have hE2 : C₁ * Real.sqrt x * L ^ 4 ≤ C₂ * Real.sqrt x * L ^ 4 := by
      have : 0 ≤ Real.sqrt x * L ^ 4 := by positivity
      nlinarith
    have hE3 : 2 * Real.sqrt Y * Real.log Y ≤ 32 * Real.sqrt x * L ^ 4 := by
      have h1 : Real.sqrt Y * Real.log Y ≤ (2 * Real.sqrt x) * (2 * L) :=
        mul_le_mul hsY hlogY hlogY0 (by positivity)
      nlinarith
    have hgoal : Chebyshev.theta x < Chebyshev.theta Y := by
      have hpos : 0 < Real.sqrt x * L ^ 4 := by positivity
      nlinarith
    exact hgoal

theorem gaps_of_RH (hRH : RiemannHypothesis) :
    ∃ C A : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∃ p : ℕ, p.Prime ∧ X < p ∧ (p : ℝ) ≤ X + C * Real.sqrt X * Real.log X ^ A := by
  obtain ⟨C, hC⟩ := gaps_of_zeta (zetaNonvanishing_of_RH hRH)
  refine ⟨C, 4, fun X hX ↦ ?_⟩
  obtain ⟨p, hp, h1, h2⟩ := hC X hX
  refine ⟨p, hp, h1, ?_⟩
  have e : Real.log X ^ (4 : ℝ) = Real.log X ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [e]
  exact h2

/-- Prime gaps under GRH (proved with `A = 4`). -/
theorem gaps_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∃ C A : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∃ p : ℕ, p.Prime ∧ X < p ∧ (p : ℝ) ≤ X + C * Real.sqrt X * Real.log X ^ A := by
  obtain ⟨C, hC⟩ := gaps_of_zeta (zetaNonvanishing_of_GRH hGRH)
  refine ⟨C, 4, fun X hX ↦ ?_⟩
  obtain ⟨p, hp, h1, h2⟩ := hC X hX
  refine ⟨p, hp, h1, ?_⟩
  have e : Real.log X ^ (4 : ℝ) = Real.log X ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [e]
  exact h2

end ErdosGRH
