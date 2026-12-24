# Adelic Linear Forms in Logarithms, Logarithmic Matrix Pencils, and Arbitrary-Degree $k$-Free Polynomial Sieves

A 63-page monograph and companion Lean 4.36.0 + Mathlib v4.36.0 library developing two independent, complementary Diophantine programs with cleanly disjoint external dependency chains:
- **Part I (Logarithms and Matrix Pencils; Theorems A–D):** Mixed conjugate-rank lower bounds for linear forms in logarithms ($\mu(\log a) = \mu(\pi) = 2$), rational and general adelic product theorems ($\mu_p(\log_p a) = 2$), noncommutative-rank return counts $D(1) = n - \operatorname{ncrk}(\mathcal{M})$ and Harder–Narasimhan successive-minima slopes for logarithmic matrix pencils, and Galois-equivariant slopes with decomposition-group flags and free archimedean period directions $2\pi i T$—resting on G. V. and D. V. Chudnovsky's 2026 interpolation papers, which build on OpenAI's September 24, 2026 separated-weight determinant method (zero dependence on Vojta's conjecture).
- **Part II (Arbitrary-Degree $k$-Free Polynomial Sieves; Theorems E–F):** Short-interval radical-quotient spacing, uniform moving-coefficient local evaluation-depth spacing, and complete $k$-fold prime-power record convergence in total variation for arbitrary-degree univariate and multivariate polynomials (with sharp error $O_\varepsilon(B^{-1+1/k+\varepsilon})$ and bounded-variation/Lipschitz test convergence)—built solely on OpenAI's December 11, 2026 effective truncated Vojta inequality (Theorem A; zero dependence on Part I).

Nick Etz and Jason Gray. Assisted by OpenAI Astra and Anthropic Claude.

[Read the paper (PDF, 63 pp.)](papers/adelic-linear-forms-in-logarithms-and-k-free-sieves/Adelic-Linear-Forms-in-Logarithms-and-k-Free-Polynomial-Sieves.pdf) · [LaTeX source](papers/adelic-linear-forms-in-logarithms-and-k-free-sieves/Adelic-Linear-Forms-in-Logarithms-and-k-Free-Polynomial-Sieves.tex) · [Proof audit](papers/adelic-linear-forms-in-logarithms-and-k-free-sieves/PROOF-AUDIT.md) · [Lean 4.36.0 library](Lean/AdelicLogarithmsAndKFreeSieves.lean) · [Axiom audit](Lean/AXIOM-AUDIT.txt)

## The results

- **Theorem A (Mixed conjugate-rank lower bound and sharp real/CM exponents; Theorem 2.2 and Corollary 2.3).** Proves $|h \cdot L + y \cdot B| \ge c H^{-(n-1+Z)-\varepsilon}$ for mixed linear forms in logarithms and algebraic numbers, yielding optimal irrationality exponents $\mu(\log a) = \mu(\pi) = 2$ and sharp mixed exponents over totally real and CM fields.
- **Theorem B (Adelic product theorems and $\mu_p(\log_p a) = 2$; Theorems 3.1 and 3.4; Corollaries 3.2–3.3).** Proves rational and general adelic Subspace-type product theorems for logarithms via polynomial deformation of a single separated-weight determinant, yielding $\mu_p(\log_p a) = 2$ for every positive rational $p$-adic unit $a \neq 1$ and recovering Yu's Ridout theorem for $\pi$ as a corollary.
- **Theorem C (Logarithmic matrix pencils, noncommutative rank, and Harder–Narasimhan slopes; Theorems 4.1, 4.2, and 4.5; Corollary 4.9; Proposition 4.10).** Proves that small-return counts are governed by noncommutative rank ($D(1) = n - \operatorname{ncrk}(\mathcal{M})$), establishes homogeneous and uniform covering exponents with Mahler duality $\kappa(L) = 1/\omega(L^{\mathsf{T}})$, proves convergence of successive-minima slopes to the Harder–Narasimhan filtration, and derives the rectangular blow-up formula $bD(a/b) = bn - \operatorname{ncrk}(\operatorname{Mat}_{a,b}(\mathcal{M}))$.
- **Theorem D (Galois-equivariant slopes, conjugate logarithms, and free archimedean period direction; Theorems 5.2, 5.3, and 5.4; Proposition 5.8).** Proves Galois-equivariant Harder–Narasimhan slope convergence with decomposition-group stable flags, optimal conjugate-logarithm slopes over totally real and CM fields, and exact handling of the free archimedean period direction $2\pi i T$.
- **Theorem E (Short-interval radical-quotient spacing and complete $k$-fold record convergence; Theorems 6.1 and 6.6; Proposition 6.7; Corollary 6.8).** Proves short-interval spacing of radical quotients for any fixed squarefree $F \in \mathbb{Z}[T]$ in $[-B^K, B^K]$ and weighted total-variation convergence of the complete $k$-fold prime-power record with error $O_\varepsilon(B^{u+(1-u)/k+\varepsilon} + B^{Ku+\varepsilon})$ (giving $k$-free density error $O_\varepsilon(B^{1/k+\varepsilon})$ and sharp exponent verification).
- **Theorem F (Uniform moving-coefficient evaluation-depth spacing and multivariate $k$-free sieve; Theorems 7.4, 7.7, and 7.8; Corollary 7.9).** Proves uniform spacing of local evaluation depth $a_p(F, t)$ over moving coefficients of polynomial size via coefficient-space logarithmic differentials and finite-direction slicing, deducing multivariate total-variation convergence on complete records for all coordinatewise bounded-variation and Lipschitz tests and the multivariate/simultaneous $k$-free sieve with error $O_\varepsilon(B^{D-1+1/k+\varepsilon})$.

## Scope and correction notice — December 23, 2026

- **Theorem D:** the opening hypothesis is that the elements supporting the Galois module are units at **every place over the primes in $S$**, as in the detailed §5 setup. Ordinary $S$-units need not satisfy this: for example, 2 is not a unit at 2. Extending the logarithm by $\log_2(2)=0$ does not give the stated slope conclusion. The archimedean example in D(iii) additionally requires the norm-one elements to be multiplicatively independent modulo torsion (see Theorem 5.4), or that relations and periods be collected before constructing the coefficient space.
- **Theorem 5.3 on a proper support:** for a support $W$ of real dimension $s$, the leading coefficient of $N^{n-\beta s}$ with the inherited sup norm is $2^n\operatorname{vol}_W(W\cap[-1,1]^m)/\operatorname{covol}_W(\iota\mathcal O_K\cap W)$, measuring the section and covolume in the same measure. Use the corresponding anti-invariant lattice in the CM case. The full ambient formula is unchanged. The diagonal in $\mathbb R^2$ has section length $2\sqrt2$ and lattice covolume $\sqrt2$, not the unit-coordinate section length 2.
- **Corollary 7.9:** a joint record factors through the product record only on nonzero products. At $(0,1)$ and $(0,4)$ for $F_1=x,F_2=y$ and $k=2$, the product record is the same failure symbol, but the second individual record differs. The simultaneous statement should use a common failure symbol when any factor is zero, or remove that exceptional set before factoring and bound its error separately by the polynomial zero count. The simultaneous nonzero $k$-free indicator already vanishes on this set.

These qualifications restore the domains of the detailed arguments and the proper-support normalization. They are not an independent proof of all the headline results. The existing PDF, TeX, Lean and release tags are retained pending a revised edition.

## External hypotheses and formalization status

**Lean status.** The Lean does not yet prove Theorems A–F. Their statements enter as `Prop` fields of `PartILogarithmModel` and `PartIIVojtaSieveModel` in `Hypotheses.lean`, so the Lean assumes them and checks only the supporting results listed below. A full Lean formalization of Theorems A–F is forthcoming.

The Lean 4.36.0 + Mathlib v4.36.0 library (`Lean/AdelicLogarithmsAndKFreeSieves/`) verifies **50 audited declarations** using only standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`; see [AXIOM-AUDIT.txt](Lean/AXIOM-AUDIT.txt)):
- **44 unconditional theorems** covering the passage from a linear-form bound to an irrationality exponent ($\mu = \omega + 1$, as used for $\mu(\log a)$, $\mu(\pi)$ and $\mu(\log 2/\log 3)$; the linear-form bounds themselves are not formalized), mixed-rank exponent tables, Dedekind conjugate-rank bound $Z \ge d$, unitriangular determinant invariance (Lemma 2.5 core), adelic parameter chains, coordinate-direction exponential decay, center-direction exponential growth (`adelic_center_growth`), all-primes $p$-adic convergence radii for every $p \ge 2$ including $p = 2$ (Lemma 3.7), simplex-box lattice constants (Lemma 2.7), flag-degree Abel summation, submodularity, exact-sequence additivity, greedy matroid slope convexity, annihilator duality, Mahler transference reciprocity, rectangular blow-up bounds, discrete period-direction exclusion (Theorem 5.4), full multivariate Gauss-valuation multiplicativity and local evaluation-depth properties (Lemma 7.1, 14 declarations), full inductive Schwartz–Zippel polynomial zero-counting over any integral domain (Lemma 7.2), short-interval sieve exponents (Theorem 6.6 and Proposition 6.7), contact height split (Theorem 7.4), and multivariate sieve error exponents (Theorem 7.8 and Corollary 7.9).
- **6 headline interface theorems** (`theorem_A`–`theorem_F` in `Paper.lean`), one for each of Theorems A–F. These are not formalizations of the headline theorems: each statement is a list of `Prop` fields of `PartILogarithmModel` or `PartIIVojtaSieveModel` (`Hypotheses.lean`), and each proof returns fields of that structure that record the paper's results as assumptions, after feeding in some of the unconditional lemmas above. `theorem_A`–`theorem_D` use only `PartILogarithmModel` and `theorem_E`–`theorem_F` only `PartIIVojtaSieveModel`, so the Lean records the paper's dependency split, not a proof of the theorems; there are no custom axioms.

The full analytic, interpolation, lattice and algebraic-geometric proofs remain on paper (`[W]`).

See [PROOF-AUDIT.md](papers/adelic-linear-forms-in-logarithms-and-k-free-sieves/PROOF-AUDIT.md) for the full claim-by-claim status across all 63 pages.

## Build and verify

Verify checksums, Lean 4.36.0 build, and axiom audit from a clean standalone clone:

```sh
bash scripts/verify.sh
```

Inside the monorepo with the shared Mathlib cache:

```sh
bash scripts/verify.sh --shared-packages ../../tools/lean/.lake/packages
```

Rebuild the 62-page PDF (three passes):

```sh
cd papers/adelic-linear-forms-in-logarithms-and-k-free-sieves
pdflatex -interaction=nonstopmode -halt-on-error Adelic-Linear-Forms-in-Logarithms-and-k-Free-Polynomial-Sieves.tex
pdflatex -interaction=nonstopmode -halt-on-error Adelic-Linear-Forms-in-Logarithms-and-k-Free-Polynomial-Sieves.tex
pdflatex -interaction=nonstopmode -halt-on-error Adelic-Linear-Forms-in-Logarithms-and-k-Free-Polynomial-Sieves.tex
```

## License

Code and Lean formalization are distributed under the [MIT License](LICENSE). The manuscript (PDF and LaTeX source) is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Part of the Eidetic Arithmetic release program.
