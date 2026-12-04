# Primes in arithmetic progressions from the Lean proof of GRH

Rahil Banthia · December 2026

A Lean 4 proof that the Generalized Riemann Hypothesis for Dirichlet L-functions gives

$$\psi(x;q,a)=\frac{x}{\varphi(q)}+O\big(\sqrt{x}\,\log^4(qx)\big)$$

with one constant for every modulus $q$, every unit $a$ and every $x\ge 2$, together with three corollaries: a prime in every interval $(X, X+C\sqrt{X}\log^4 X]$, a prime $\equiv b \pmod q$ below $Cq^2\log^8 q$, and a bound $y\le Cx\log^4 x$ for rationally aligned coverings in [Erdős problem 687](https://www.erdosproblems.com/687).

Every theorem is stated with GRH (or RH, or $\zeta(s)\ne 0$ for $\Re s>1/2$) as an explicit hypothesis. `ErdosGRH/Discharged.lean` then supplies that hypothesis from the Lean proof of GRH by Levent Alpöge with Claude, in the compact edition at [lsernau/grh-lean](https://github.com/lsernau/grh-lean). No `sorry`; the discharged theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Status

- **The conditional theorems are ordinary mathematics given GRH.** Their proofs are checked by Lean and use nothing beyond Mathlib and the hypothesis. They stand whatever happens to any proof of GRH.
- **The discharged theorems are only as good as the Lean proof of GRH.** That proof is machine-checked (794 modules replayed by `leanchecker` and accepted by six kernels in [Michael Rubinstein's independent check](https://mrubinst.github.io/grh-lean-compact-check/)), but no mathematician has refereed it and no paper accompanies it ([grh-lean README](https://github.com/lsernau/grh-lean)). Read "unconditional" below in that sense.
- The results are classical in strength or weaker. Under GRH the standard error term is $O(\sqrt{x}\log^2 x)$; this proof loses two logarithms (see the proof route). What is new is the Lean proof, uniform in the modulus, and its connection to the Lean GRH.

## The theorems

The hypotheses are the Prop from grh-compact's `src/Statements.lean` and one defined here:

```lean
-- grh-compact src/Statements.lean (imports only Mathlib)
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

-- ErdosGRH/Bridge/Nonvanishing.lean
def ZetaNonvanishingRightOfHalf : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0
```

`DirichletLNonvanishingRightOfHalf` covers every character, real ones included, so it excludes Siegel zeros. `ArithmeticFunction.vonMangoldt.residueClass a n` is Mathlib's $\Lambda(n)$ restricted to $n\equiv a \pmod q$, so the sum in the first theorem is $\psi(x;q,a)$.

**Primes in progressions, uniformly in the modulus** (`ErdosGRH/Bridge/PsiAP.lean`):

```lean
theorem psi_AP_of_GRH_four (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n)
          - x / (q.totient : ℝ)| ≤ C * Real.sqrt x * Real.log ((q : ℝ) * x) ^ 4
```

The bound is nontrivial for $q$ up to about $\sqrt{x}/\log^4 x$.

**Prime gaps** (`ErdosGRH/Corollaries/Gaps.lean`): for every $X\ge 2$ there is a prime in $(X, X+C\sqrt{X}\log^4 X]$.

```lean
theorem gaps_of_zeta (hζ : ZetaNonvanishingRightOfHalf) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∃ p : ℕ, p.Prime ∧ X < p ∧ (p : ℝ) ≤ X + C * Real.sqrt X * Real.log X ^ 4
```

`gaps_of_RH` derives the same from Mathlib's `RiemannHypothesis`, and `gaps_of_GRH` from GRH. This case is not new: [AIOvernight/rh-prime-error](https://github.com/AIOvernight/rh-prime-error) proves it with $\log^2$ (see Related work). It is here because it is the $q=1$ case of the same engine and was the first end-to-end test of it.

**Least prime in a progression** (`ErdosGRH/Corollaries/Linnik.lean`): for $q\ge 2$ and $\gcd(b,q)=1$ there is a prime $p\equiv b\pmod q$ with $p\le Cq^2\log^8 q$.

```lean
theorem linnik_of_GRH_eight (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∃ C : ℝ, ∀ q b : ℕ, 2 ≤ q → b.Coprime q →
      ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD q] ∧ (p : ℝ) ≤ C * (q : ℝ) ^ 2 * Real.log q ^ 8
```

**Aligned coverings in Erdős problem 687** (`ErdosGRH/Corollaries/Aligned.lean`). Erdős 687 asks for the largest $Y(x)$ such that one residue class $a_p$ for each prime $p\le x$ can cover $[1,y]$, and in particular whether $Y(x)\ll x^{1+o(1)}$. Call a choice of classes *aligned* with the linear form $Dn+B$ if every prime $p\le x$ with $p\nmid D$ uses the class on which $p \mid Dn+B$:

```lean
def Aligned (a : ℕ → ℕ) (D B x : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ x → ¬ p ∣ D → p ∣ D * a p + B

theorem aligned_cover_le_of_GRH_four (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∃ C : ℝ, ∀ (x D B y : ℕ) (a : ℕ → ℕ), 2 ≤ x → 1 ≤ D → B.Coprime D →
      Aligned a D B x → D * y + B ≤ x ^ 2 →
      (∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ ¬ p ∣ D ∧ m ≡ a p [MOD p]) →
      (y : ℝ) ≤ C * x * Real.log x ^ 4
```

So, under GRH, an aligned covering (with $Dy+B\le x^2$) has length at most $Cx\log^4 x$: the strong form of the question holds on this family. The proof: an aligned covering leaves no prime above $x$ among $Dm+B$, $1\le m\le y$, while the progression bound puts about $Dy/\varphi(D)\ge y$ of them there. This says nothing about general coverings.

**Other forms.** `psi_AP_of_GRH`, `gaps_of_RH`, `linnik_of_GRH` and `aligned_cover_le_of_GRH` are the same statements with the exponent quantified (`∃ C A : ℝ`, `... ^ A`). `ErdosGRH/Corollaries/EpsForms.lean` has the ε-forms:

```lean
theorem gaps_eps_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
      ∃ p : ℕ, p.Prime ∧ X < p ∧ (p : ℝ) ≤ X + C * (X : ℝ) ^ (1 / 2 + ε)

theorem linnik_eps_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ q b : ℕ, 1 ≤ q → b.Coprime q →
      ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD q] ∧ (p : ℝ) ≤ C * (q : ℝ) ^ (2 + ε)

theorem aligned_cover_eps_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ (x D B y : ℕ) (a : ℕ → ℕ), 2 ≤ x → 1 ≤ D → B.Coprime D →
      Aligned a D B x → D * y + B ≤ x ^ 2 →
      (∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ ¬ p ∣ D ∧ m ≡ a p [MOD p]) →
      (y : ℝ) ≤ C * (x : ℝ) ^ (1 + ε)
```

The gap form is also a consequence of $Y(x)\ll x^{1+o(1)}$: if $p<p'$ are consecutive primes, every $p+m$ with $1\le m<p'-p$ has a prime factor $\ell\le\sqrt{p'-1}$, so the classes $a_\ell\equiv -p$ cover $[1,p'-p-1]$ and $p'-p-1\le Y(\lfloor\sqrt{p'-1}\rfloor)$. A positive answer to Erdős 687 would therefore give prime gaps of RH strength.

**Discharged forms** (`ErdosGRH/Discharged.lean`). Each statement above, with the hypothesis removed, applied to grh-compact's `LFunction_ne_zero_of_half_lt_re` or `riemannHypothesis`:

| Conditional | Discharged |
|---|---|
| `psi_AP_of_GRH_four`, `psi_AP_of_GRH` | `psi_AP_four_unconditional`, `psi_AP_unconditional` |
| `gaps_of_zeta`, `gaps_of_RH` | `gaps_four_unconditional`, `gaps_unconditional` |
| `linnik_of_GRH_eight`, `linnik_of_GRH` | `linnik_eight_unconditional`, `linnik_unconditional` |
| `aligned_cover_le_of_GRH_four`, `aligned_cover_le_of_GRH` | `aligned_cover_four_unconditional`, `aligned_cover_unconditional` |
| `gaps_eps_of_GRH`, `linnik_eps_of_GRH`, `aligned_cover_eps_of_GRH` | `gaps_eps_unconditional`, `linnik_eps_unconditional`, `aligned_cover_eps_unconditional` |

## Proof route

Classical in outline, arranged so that Lean never needs zero counting, the explicit formula, a truncated Perron formula or the residue theorem. One abstract engine (`Bridge/Engine.lean`) takes a `BridgeInput`: coefficients $a(n)$ with $|a(n)|\le\Lambda(n)$, an entire $E$ whose $-E'/E$ is their Dirichlet series up to a simple pole at 1, $E\ne 0$ on $\Re s>1/2$, $|E(s)|\le M(1+|s|)^2$ on $\Re s\ge 1/2$, and $|E(2+it)|\ge 1/4$. Every constant in the engine is absolute, so one constant serves every modulus.

1. **Input.** For a character $\chi \bmod q$, $E$ is $L(s,\chi)$, times $(s-1)$ when $\chi$ is principal. Its growth bound, with $M=4q$, is adapted from grh-lean (`Bridge/Growth.lean`). GRH enters only as $E\ne0$ on $\Re s>1/2$ (`Bridge/Nonvanishing.lean`).
2. **Log-derivative by Borel–Carathéodory.** A holomorphic logarithm of $E$ on a disc centred at $2+it$, Borel–Carathéodory, then a Cauchy estimate give $|E'/E(\sigma+it)|\le 144\,\delta^{-2}\log(M(|t|+5))$ for $1/2+\delta\le\sigma\le 2$. Under GRH the whole half-plane is zero-free, so no zeros are counted. The price is $\delta^{-2}$; with $\delta=1/\log x$ this is where $\log^4$ comes from instead of $\log^2$.
3. **Perron with an absolutely convergent kernel.** Mellin inversion of $(1-u)_+$ writes $\psi_1(y)=\sum_{n\le y}a(n)(y-n)$ as an integral over $\Re s=2$ against $y^{s+1}/(s(s+1))$. The difference kernel $K(s)=((x+h)^{s+1}-x^{s+1})/(h\,s(s+1))$ is formed before the contour moves; differencing after the shift would only give $x^{3/4}$.
4. **The pole without residues.** The principal character's term $\int K/(s-1)$ is computed exactly on $\Re s=2$ by Fubini ($1/(s-1)=\int_1^\infty u^{-s}\,du$).
5. **Contour shift.** $K\cdot E'/E$ is holomorphic on $\Re s>1/2$ and is $O(\log|t|/t^2)$ on the strip, so rectangles and $T\to\infty$ move the integral to $\Re s=1/2+\delta$, crossing no pole.
6. **Engine.** Bounding the new line gives $\big|(\psi_1(x+h)-\psi_1(x))/h-\rho\,(x-1+h/2)\big|\le C\,\delta^{-2}(x+h)^{1/2+\delta}\log(M(T+5))\log(T+5)$ with $T=(x+h)/h$ and $\rho=1$ for the principal character, $0$ otherwise.
7. **Progressions.** Character orthogonality averages the engine over the $\varphi(q)$ characters. Since $\psi(\cdot;q,a)$ is nondecreasing, it is squeezed between the averages over $[x-h,x]$ and $[x,x+h]$; take $h=\varphi(q)\sqrt{x}$ and $\delta=1/\log x$. When $\varphi(q)>\sqrt{x}/4$ the trivial bound suffices.

The corollaries are short: positive increments of $\theta$ force primes (gaps), $x=Kq^2\log^8 q$ makes the main term beat the error (Linnik), and aligned coverings compare the progression count with $\theta(x)$ plus prime powers (Erdős 687).

## Build and check

Needs [elan](https://github.com/leanprover/elan). `lean-toolchain` pins Lean v4.35.0; Lake fetches grh-lean at `72fead10` (its `grh-compact` folder) and Mathlib at `56a00585`, the commit grh-compact pins.

```sh
lake exe cache get               # Mathlib build cache
LEAN_NUM_THREADS=8 lake build    # compiles grh-compact (no cache exists for it), then ErdosGRH
lake env lean ErdosGRH/Discharged.lean
```

From a fresh clone on a 32-core Windows machine with 47 GB of memory: the cache download took 4 minutes and `lake build` 55 minutes at 8 threads, almost all of it grh-compact's 794 modules (that machine ran out of memory at Lake's default parallelism). grh-lean's README quotes one to two hours on 12 cores and 24 GB. The last command takes about 20 seconds and prints, for each of the eleven discharged theorems,

```
'ErdosGRH.psi_AP_four_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
```

To replay the kernel check of a module (one process per module keeps memory bounded):

```sh
lake env leanchecker ErdosGRH.Discharged
```

## Layout

| Path | Contents |
|---|---|
| `ErdosGRH/Bridge/Defs.lean` | `entireL`, `psi1`, the kernel, `BridgeInput` |
| `ErdosGRH/Bridge/{EntireL,Growth,LowerBound,Nonvanishing}.lean` | the analytic input for each character; GRH enters in `Nonvanishing` |
| `ErdosGRH/Bridge/{HolLog,LogDeriv}.lean` | holomorphic logarithm, Borel–Carathéodory, the log-derivative bound |
| `ErdosGRH/Bridge/{PerronKernel,Perron,MainTerm,Kernel}.lean` | Mellin inversion of $(1-u)_+$, Perron for $\psi_1$, the pole term, kernel bounds |
| `ErdosGRH/Bridge/{ContourShift,VerticalBound,Engine}.lean` | the shift to $\Re s=1/2+\delta$ and the engine |
| `ErdosGRH/Bridge/{Sandwich,Zeta,Orthogonality,PsiAP}.lean` | $q=1$, then general $q$ |
| `ErdosGRH/Corollaries/` | gaps, Linnik, aligned coverings, ε-forms |
| `ErdosGRH/Discharged.lean` | the discharge against grh-compact, with `#print axioms` |
| `ErdosGRH/{Smoke,SmokeFinal}.lean` | a small check that GRH rules out real zeros of $L(\sigma,\chi)$ for $\sigma>1/2$ |

About 3,850 lines. Only `Discharged.lean` and `SmokeFinal.lean` import grh-compact's `Main`: its import cone makes classical decidability a global instance and changes the default `simp` set, which breaks `decide` downstream. Every other file imports only Mathlib and grh-compact's `Statements`, so the conditional theorems do not depend on the GRH development at all.

## Related work

To our knowledge (GitHub repository and code search, 4 December 2026), this is the first Lean proof of a square-root error term for $\psi(x;q,a)$ itself that is uniform in the modulus, conditional or discharged, and the first such GRH consequence discharged against the Lean GRH. Private or unindexed work would not show up in such a search.

- [mizar/PseudoPrimeLean](https://github.com/mizar/PseudoPrimeLean) formalizes the explicit GRH bounds of [Lamzouri, Li and Soundararajan](https://arxiv.org/abs/1309.3595), with GRH for primitive characters as a hypothesis. They include uniform explicit bounds for weighted prime sums twisted by characters, and their Corollary 1.2: the least prime $\equiv a \pmod q$ is at most $(\varphi(q)\log q)^2$ for $q\ge 4$ (`exists_least_prime_in_residue_le_totient_log_sq`). That is sharper than `linnik_of_GRH_eight` here, and was in Lean before it.
- [AIOvernight/rh-prime-error](https://github.com/AIOvernight/rh-prime-error) proves that RH is equivalent to $\psi(x)=x+O(x^{1/2+\varepsilon})$ for every $\varepsilon>0$, von Koch's bounds $\psi(x),\theta(x)=x+O(\sqrt{x}\log^2 x)$ under RH, and a prime in $(x, x+C\sqrt{x}\log^2 x]$ for large $x$ under RH. Its gap result is sharper than `gaps_of_RH` here, on the same Lean and Mathlib pins.
- [dickie81/number-theory](https://github.com/dickie81/number-theory) proves, with GRH as a hypothesis, Linnik's theorem with every exponent above 2 (`LinnikGRH.linnik_two`) and $\psi(x;q,a)-x/\varphi(q)=O(x^{1/2+\eta})$ for each fixed $q$, with a constant depending on $q$. Its uniform-in-$q$ bound (`ChiUniform.psiChi_le_uniform`) is unconditional, at $x^{11/12+\eta}$. Our ε-forms of the gap and Linnik results overlap with these.
- [Taheri and Saleh, *On the number of elite primes*, arXiv:2611.19610](https://arxiv.org/abs/2611.19610), with a Lean formalization at [tali7965/Elite-prime-LEAN](https://github.com/tali7965/Elite-prime-LEAN), takes uniform GRH bounds as explicit hypotheses: $\lvert\sum_{p\le x}\chi(p)\rvert\le c_0\sqrt{x}\log(qx)$ for every $q$ and $\chi\ne 1$, and $|\pi(x;q,a)-\mathrm{li}(x)/\varphi(q)|\le C\sqrt{x}\log x$ for $q\le x$. Those have a single logarithm, so the $\log^4$ bound here does not discharge them.
- Other RH consequences in Lean, all for $q=1$: [Flaman55/RHShortIntervals](https://github.com/Flaman55/RHShortIntervals) ($\psi(x)=x+O(x^{1/2+\delta})$ and gaps $x^{1/2+\varepsilon}$, also by a Borel–Carathéodory log-derivative bound), [google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) ($|\psi(x)-x|\le\frac78\sqrt{x}\log^2 x$ for $x\ge 5000$), used by [ryankalfus/rh-mills-cubes-lean](https://github.com/ryankalfus/rh-mills-cubes-lean) for a prime between consecutive cubes.
- A repository reported elsewhere to contain a GRH bound for primes in progressions, jonhanke/analytic-number-theory-lean, is no longer public, so we could not check what it proves.

For the unconditional side of Erdős 687, see [anotb/erdos-687-log-gain](https://github.com/anotb/erdos-687-log-gain): $Y(x)\ll x^2/(\log x)^{2+1/8}$, with Lean proofs.

## Credits and license

Rahil Banthia directed the work. Anthropic's Claude (via Claude Code) wrote the Lean code and this README; Google's Gemini 4 Neon (via Antigravity) helped choose the proof strategy.

The GRH theorems come from Levent Alpöge's Lean proof of RH and GRH for Dirichlet L-functions, written with Claude ([remark](https://alpo.ge/remark.pdf)), in the compact rewriting by Luke Sernau and colleagues at Anthropic, with Claude, at [lsernau/grh-lean](https://github.com/lsernau/grh-lean). `Bridge/EntireL.lean`, `Bridge/Growth.lean` and two definitions in `Bridge/Defs.lean` adapt code from grh-lean (Apache-2.0, Copyright 2026 Anthropic, PBC); see `NOTICE` and `LICENSE-grh-lean`.

Apache-2.0 (`LICENSE`). To cite, see `CITATION.cff`.
