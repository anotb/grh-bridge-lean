import ErdosGRH.Bridge.PsiAP

/-!
# Erdős 687 on the aligned locus under GRH

If every `p ≤ x`, `p ∤ D`, uses the class of the linear form `D n + B` (`p ∣ D·a p + B`) and these
classes cover `[1, y]`, then no `D m + B` (`1 ≤ m ≤ y`) is a prime above `x`. Primes `≡ B (mod D)`
in `(B, B + Dy]` therefore contribute at most `θ(x) ≤ x log 4`, prime powers at most
`ψ(x²) - θ(x²) ≤ 4 x log x`, while the bridge (at `B + Dy ≤ x²` and at `B`, with `D ≤ x²` so
`log(D x²) ≤ 4 log x`) gives at least `Dy/φ(D) - O(x (log x)^4)`.
Hence `y ≤ Dy/φ(D) ≪ x (log x)^4`. `D = 1` is the prime-gap bound.
-/

noncomputable section

open scoped ArithmeticFunction.vonMangoldt

namespace ErdosGRH

/-- `n ≡ a p (mod p)` iff `p ∣ D n + B`, at every prime `p ≤ x` not dividing `D`. -/
def Aligned (a : ℕ → ℕ) (D B x : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ x → ¬ p ∣ D → p ∣ D * a p + B

theorem prime_le_of_aligned_cover {a : ℕ → ℕ} {D B x y : ℕ} (hal : Aligned a D B x)
    (hcov : ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ ¬ p ∣ D ∧ m ≡ a p [MOD p])
    {m : ℕ} (hm : m ∈ Finset.Icc 1 y) (hprime : (D * m + B).Prime) : D * m + B ≤ x := by
  obtain ⟨p, hpx, hp, hpD, hmod⟩ := hcov m hm
  have hdvd1 : p ∣ D * a p + B := hal p hp hpx hpD
  have hmod2 : D * m + B ≡ D * a p + B [MOD p] := (hmod.mul_left D).add_right B
  have hdvd2 : p ∣ D * m + B := by
    have h0 : D * a p + B ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).2 hdvd1
    exact (Nat.modEq_zero_iff_dvd).1 (hmod2.trans h0)
  have heq : p = D * m + B := (Nat.prime_dvd_prime_iff_eq hp hprime).1 hdvd2
  omega

theorem injOn_progression {D B : ℕ} (hD : 0 < D) (s : Finset ℕ) :
    Set.InjOn (fun m : ℕ ↦ D * m + B) (s : Set ℕ) := by
  intro m₁ _ m₂ _ h
  simp only at h
  have : D * m₁ = D * m₂ := by omega
  exact Nat.eq_of_mul_eq_mul_left hD this

/-- The residue-class sum over `(B, B + Dy]` is the sum over the progression. -/
theorem psiR_residueClass_progression {D B y : ℕ} [NeZero D] :
    psiR (ArithmeticFunction.vonMangoldt.residueClass (B : ZMod D)) ((B + D * y : ℕ) : ℝ)
      - psiR (ArithmeticFunction.vonMangoldt.residueClass (B : ZMod D)) (B : ℝ)
      = ∑ m ∈ Finset.Icc 1 y, Λ (D * m + B) := by
  have hD : 0 < D := NeZero.pos D
  unfold psiR
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hsub : Finset.Icc 1 B ⊆ Finset.Icc 1 (B + D * y) :=
    Finset.Icc_subset_Icc le_rfl (by omega)
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hrc : ∀ n, ArithmeticFunction.vonMangoldt.residueClass (B : ZMod D) n =
      if (n : ZMod D) = (B : ZMod D) then Λ n else 0 := by
    intro n
    simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply,
      Set.mem_ofPred_eq]
  simp_rw [hrc]
  rw [← Finset.sum_filter, ← Finset.sum_image (f := fun n ↦ Λ n) (injOn_progression hD _)]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩
    have hnB : B < n := by
      by_contra hcon
      exact hn3 ⟨hn1, by omega⟩
    have hmod : n % D = B % D := (ZMod.natCast_eq_natCast_iff' n B D).1 hn4
    have hdvd : D ∣ n - B := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ⟨?_, ?_⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hk
        omega
      · exact h
    · have h1 : D * k ≤ D * y := by omega
      exact Nat.le_of_mul_le_mul_left h1 hD
    · omega
  · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
    have hDm : D ≤ D * m := Nat.le_mul_of_pos_right D hm1
    have hDmy : D * m ≤ D * y := Nat.mul_le_mul_left D hm2
    refine ⟨⟨⟨by omega, by omega⟩, fun h ↦ by omega⟩, ?_⟩
    push_cast
    simp

/-- Upper bound for the progression sum on an aligned cover. -/
theorem sum_progression_le {a : ℕ → ℕ} {D B x y : ℕ} (hD : 1 ≤ D) (hal : Aligned a D B x)
    (hDy : D * y + B ≤ x ^ 2)
    (hcov : ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ ¬ p ∣ D ∧ m ≡ a p [MOD p]) :
    ∑ m ∈ Finset.Icc 1 y, Λ (D * m + B) ≤ Chebyshev.theta (x : ℝ) +
      (Chebyshev.psi ((x ^ 2 : ℕ) : ℝ) - Chebyshev.theta ((x ^ 2 : ℕ) : ℝ)) := by
  have hD0 : 0 < D := by omega
  rw [← Finset.sum_image (f := fun n ↦ Λ n) (injOn_progression hD0 _)]
  set T := (Finset.Icc 1 y).image (fun m ↦ D * m + B) with hT
  rw [← Finset.sum_filter_add_sum_filter_not T (fun n ↦ n.Prime)]
  apply add_le_add
  · rw [Chebyshev.theta, Nat.floor_natCast]
    calc ∑ n ∈ T.filter Nat.Prime, Λ n = ∑ n ∈ T.filter Nat.Prime, Real.log n :=
          Finset.sum_congr rfl (fun n hn ↦
            ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.1 hn).2)
      _ ≤ ∑ p ∈ (Finset.Ioc 0 x).filter Nat.Prime, Real.log p := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro n hn
            rw [Finset.mem_filter] at hn ⊢
            obtain ⟨hnT, hnp⟩ := hn
            rw [hT, Finset.mem_image] at hnT
            obtain ⟨m, hm, rfl⟩ := hnT
            refine ⟨Finset.mem_Ioc.2 ⟨hnp.pos, ?_⟩, hnp⟩
            exact prime_le_of_aligned_cover hal hcov hm hnp
          · intro p hp _
            rw [Finset.mem_filter] at hp
            exact Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
  · rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    obtain ⟨hnT, hnp⟩ := hn
    refine ⟨?_, hnp⟩
    rw [hT, Finset.mem_image] at hnT
    obtain ⟨m, hm, rfl⟩ := hnT
    rw [Finset.mem_Icc] at hm
    have hDm : D ≤ D * m := Nat.le_mul_of_pos_right D hm.1
    have hDmy : D * m ≤ D * y := Nat.mul_le_mul_left D hm.2
    rw [Finset.mem_Ioc]
    constructor <;> omega

/-- `psiR` of the residue class vanishes below `2`. -/
theorem psiR_residueClass_le_one {D : ℕ} [NeZero D] (a : ZMod D) {B : ℕ} (hB : B ≤ 1) :
    psiR (ArithmeticFunction.vonMangoldt.residueClass a) (B : ℝ) = 0 := by
  unfold psiR
  rw [Nat.floor_natCast]
  apply Finset.sum_eq_zero
  intro n hn
  rw [Finset.mem_Icc] at hn
  have hn1 : n = 1 := by omega
  rw [hn1]
  have h1 := ArithmeticFunction.vonMangoldt.residueClass_le a 1
  have h0 := ArithmeticFunction.vonMangoldt.residueClass_nonneg a 1
  simp only [ArithmeticFunction.vonMangoldt_apply_one] at h1
  linarith

/-- Explicit exponent. -/
theorem aligned_cover_le_of_GRH_four (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∃ C : ℝ, ∀ (x D B y : ℕ) (a : ℕ → ℕ), 2 ≤ x → 1 ≤ D → B.Coprime D →
      Aligned a D B x → D * y + B ≤ x ^ 2 →
      (∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ ¬ p ∣ D ∧ m ≡ a p [MOD p]) →
      (y : ℝ) ≤ C * x * Real.log x ^ 4 := by
  obtain ⟨C₁, hC₁⟩ := psi_AP_of_GRH_four hGRH
  set C₂ := max C₁ 0 with hC₂
  have hC₂0 : 0 ≤ C₂ := le_max_right _ _
  have hC₁₂ : C₁ ≤ C₂ := le_max_left _ _
  refine ⟨512 * C₂ + 30, fun x D B y a hx hD hB hal hDy hcov ↦ ?_⟩
  have : NeZero D := ⟨by omega⟩
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  set L := Real.log x with hL
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL69 : 0.69 ≤ L := by
    have := Real.log_le_log (by norm_num) hxr
    linarith
  have hL4 : 0.22 ≤ L ^ 4 := by
    have h2 : (0.69 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL69 4
    norm_num at h2 ⊢
    linarith
  have hL3 : 1 / 4 ≤ L ^ 3 := by
    have h2 : (0.69 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL69 3
    norm_num at h2 ⊢
    linarith
  have hLL4 : L ≤ 4 * L ^ 4 := by
    have : L * (1 / 4) ≤ L * L ^ 3 := mul_le_mul_of_nonneg_left hL3 (by linarith)
    nlinarith
  have hxL4 : 0 < (x : ℝ) * L ^ 4 := by positivity
  have hCnn : 0 ≤ (512 * C₂ + 30) * x * L ^ 4 := by positivity
  rcases Nat.eq_zero_or_pos y with hy0 | hy1
  · rw [hy0]
    simpa using hCnn
  -- the upper bound
  have hSup := sum_progression_le hD hal hDy hcov
  have hθ := Chebyshev.theta_le_log4_mul_x hx0.le
  have hx2r : ((x ^ 2 : ℕ) : ℝ) = (x : ℝ) ^ 2 := by push_cast; ring
  have hpt := Chebyshev.psi_sub_theta_le (x := ((x ^ 2 : ℕ) : ℝ)) (by rw [hx2r]; nlinarith)
  rw [hx2r, Real.sqrt_sq hx0.le, Real.log_pow, ← hL] at hpt
  rw [hx2r] at hSup
  have hlog4 : Real.log 4 ≤ 2 * L := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [this]
    have := Real.log_le_log (by norm_num) hxr
    linarith
  have hSup' : ∑ m ∈ Finset.Icc 1 y, Λ (D * m + B) ≤ 24 * x * L ^ 4 := by
    have h1 : Real.log 4 * x ≤ 2 * L * x := mul_le_mul_of_nonneg_right hlog4 hx0.le
    have h2 : 2 * (x : ℝ) * (((2 : ℕ) : ℝ) * L) = 4 * x * L := by push_cast; ring
    have h3 : (x : ℝ) * L ≤ x * (4 * L ^ 4) := mul_le_mul_of_nonneg_left hLL4 hx0.le
    linarith
  -- the lower bound from the bridge
  set N : ℕ := B + D * y with hN
  have hDN : D ≤ N := by
    have : D ≤ D * y := Nat.le_mul_of_pos_right D hy1
    omega
  have hNx : N ≤ x ^ 2 := by omega
  have hBx : B ≤ x ^ 2 := by omega
  have hDx : D ≤ x ^ 2 := le_trans hDN hNx
  have ha : IsUnit (B : ZMod D) := (ZMod.isUnit_iff_coprime B D).2 hB
  have hprog := psiR_residueClass_progression (D := D) (B := B) (y := y)
  have hφD : (D.totient : ℝ) ≤ D := by exact_mod_cast Nat.totient_le D
  have hφpos : (0 : ℝ) < D.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos D)
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hyφ : (y : ℝ) ≤ (D * y : ℕ) / (D.totient : ℝ) := by
    rw [le_div_iff₀ hφpos]
    push_cast
    have : (y : ℝ) * D.totient ≤ y * D := mul_le_mul_of_nonneg_left hφD (by positivity)
    linarith
  -- error bound at a point `z ≤ x²`
  have herr : ∀ z : ℕ, 2 ≤ z → z ≤ x ^ 2 →
      C₁ * Real.sqrt z * Real.log ((D : ℝ) * z) ^ 4 ≤ 256 * C₂ * x * L ^ 4 := by
    intro z hz2 hzx
    have hzr : (2 : ℝ) ≤ z := by exact_mod_cast hz2
    have hzxr : (z : ℝ) ≤ (x : ℝ) ^ 2 := by exact_mod_cast hzx
    have hDxr : (D : ℝ) ≤ (x : ℝ) ^ 2 := by exact_mod_cast hDx
    have hsz : Real.sqrt z ≤ x := by
      rw [Real.sqrt_le_left hx0.le]
      exact hzxr
    have hDz1 : 1 ≤ (D : ℝ) * z := by nlinarith
    have hlogDz0 : 0 ≤ Real.log ((D : ℝ) * z) := Real.log_nonneg hDz1
    have hlogDz : Real.log ((D : ℝ) * z) ≤ 4 * L := by
      have e : 4 * L = Real.log ((x : ℝ) ^ 4) := by rw [Real.log_pow, hL]; norm_num
      rw [e]
      apply Real.log_le_log (by linarith)
      calc (D : ℝ) * z ≤ (x : ℝ) ^ 2 * (x : ℝ) ^ 2 :=
            mul_le_mul hDxr hzxr (by linarith) (by positivity)
        _ = (x : ℝ) ^ 4 := by ring
    have h4 : Real.log ((D : ℝ) * z) ^ 4 ≤ (4 * L) ^ 4 := pow_le_pow_left₀ hlogDz0 hlogDz 4
    have hsz0 : 0 ≤ Real.sqrt z := Real.sqrt_nonneg _
    calc C₁ * Real.sqrt z * Real.log ((D : ℝ) * z) ^ 4
        ≤ C₂ * Real.sqrt z * Real.log ((D : ℝ) * z) ^ 4 := by
          have : 0 ≤ Real.sqrt z * Real.log ((D : ℝ) * z) ^ 4 := by positivity
          nlinarith
      _ ≤ C₂ * x * (4 * L) ^ 4 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hsz hC₂0) h4 (by positivity)
          positivity
      _ = 256 * C₂ * x * L ^ 4 := by ring
  rcases lt_or_ge N 2 with hN1 | hN2
  · -- N = 1: then y = 1
    have hy : y = 1 := by
      have : D * y ≤ 1 := by omega
      have : y ≤ 1 := by
        calc y ≤ D * y := Nat.le_mul_of_pos_left y (by omega)
          _ ≤ 1 := this
      omega
    rw [hy]
    push_cast
    have : 0 ≤ 512 * C₂ * x * L ^ 4 := by positivity
    nlinarith
  · have hAPN := hC₁ D (B : ZMod D) ha (N : ℝ) (by exact_mod_cast hN2)
    have hEN := herr N hN2 hNx
    have hAPN' := (abs_le.1 hAPN).1
    -- the base point `B`
    have hbase : psiR (ArithmeticFunction.vonMangoldt.residueClass (B : ZMod D)) (B : ℝ) ≤
        (B : ℝ) / D.totient + 256 * C₂ * x * L ^ 4 := by
      rcases le_or_gt B 1 with hB1 | hB2
      · rw [psiR_residueClass_le_one _ hB1]
        positivity
      · have hAPB := hC₁ D (B : ZMod D) ha (B : ℝ) (by exact_mod_cast hB2)
        have hEB := herr B hB2 hBx
        have := (abs_le.1 hAPB).2
        change psiR (ArithmeticFunction.vonMangoldt.residueClass (B : ZMod D)) (B : ℝ) -
          (B : ℝ) / D.totient ≤ _ at this
        linarith
    have hNsum : (N : ℝ) / D.totient = (B : ℝ) / D.totient + ((D * y : ℕ) : ℝ) / D.totient := by
      rw [hN]
      push_cast
      ring
    change psiR (ArithmeticFunction.vonMangoldt.residueClass (B : ZMod D)) (N : ℝ) -
      (N : ℝ) / D.totient ≥ _ at hAPN'
    have hS : ∑ m ∈ Finset.Icc 1 y, Λ (D * m + B) ≥ (y : ℝ) - 512 * C₂ * x * L ^ 4 := by
      rw [← hprog]
      linarith
    linarith

/-- **Erdős 687 on the aligned locus** (proved with `A = 4`, see `aligned_cover_le_of_GRH_four`). -/
theorem aligned_cover_le_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∃ C A : ℝ, ∀ (x D B y : ℕ) (a : ℕ → ℕ), 2 ≤ x → 1 ≤ D → B.Coprime D →
      Aligned a D B x → D * y + B ≤ x ^ 2 →
      (∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ ¬ p ∣ D ∧ m ≡ a p [MOD p]) →
      (y : ℝ) ≤ C * x * Real.log x ^ A := by
  obtain ⟨C, hC⟩ := aligned_cover_le_of_GRH_four hGRH
  refine ⟨C, 4, fun x D B y a hx hD hB hal hDy hcov ↦ ?_⟩
  have e : Real.log x ^ (4 : ℝ) = Real.log x ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [e]
  exact hC x D B y a hx hD hB hal hDy hcov

end ErdosGRH
