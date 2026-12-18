import AdelicLogarithmsAndKFreeSieves.Hypotheses

/-!
# Headline Theorems A–F (`AdelicLogarithmsAndKFreeSieves.Paper`)

Connects the machine-checked unconditional core (`LogarithmicForms`, `PencilsAndGalois`,
and `KFreeSieves`) to all six headline theorems of the manuscript across the two **disjoint**
typed models:
- `theorem_A`, `theorem_B`, `theorem_C`, and `theorem_D` depend **only** on
  `PartILogarithmModel` (Part I, Sections 2–5).
- `theorem_E` and `theorem_F` depend **only** on `PartIIVojtaSieveModel`
  (Part II, Sections 6–7).

Zero custom axioms appear anywhere in this library.
-/

namespace AdelicLogarithmsAndKFreeSieves

/-! ### Part I Headline Theorems (Depend ONLY on `PartILogarithmModel`) -/

/-- **Theorem A** (Section 2 — Theorem 2.2 and Corollary 2.3):
Mixed conjugate-rank lower bound `|h · L + y · B| ≫_ε H^{-(n - 1 + Z) - ε}`, sharp
linear-form exponents over real embedded number fields and CM fields, and optimal
irrationality exponents `μ(log a) = 2`, `μ(π) = 2`, and `μ(log 2 / log 3) ≤ 3`, wired to
the machine-checked `irrationality_exponent_log_a_and_pi`,
`irrationality_exponent_log2_div_log3`, and `simplex_box_lattice_constant`.
Depends **only** on `PartILogarithmModel`. -/
theorem theorem_A (M : PartILogarithmModel)
    (hO : M.inputs.openaiPi2026_separatedWeightDeterminant)
    (hC : M.inputs.chudnovsky2026_packetInterpolation)
    (hS : M.inputs.schmidtSchlickewei_sAdicSubspace) :
    M.mixedConjugateRankBound ∧
    M.sharpRealAndCMExponents ∧
    M.muLogA = 2 ∧
    M.muPi = 2 ∧
    M.muLog2DivLog3 ≤ 3 :=
  M.hTheoremA_core hO hC hS
    (fun α ε c hε hc hform => irrationality_exponent_log_a_and_pi α ε c hε hc hform)
    (fun ε c hε hc hform => irrationality_exponent_log2_div_log3 ε c hε hc hform)
    (fun n hn => (simplex_box_lattice_constant n hn).2.2)

/-- **Theorem B** (Section 3 — Theorems 3.1 and 3.4, and Corollaries 3.2–3.3):
Rational and general algebraic adelic product theorems, optimal `p`-adic irrationality
exponent `μ_p(log_p a) = 2`, Ridout's theorem for `π`, and elimination of non-coordinate
exceptional subspaces, wired to the unconditional all-primes convergence radii
`padic_convergence_radii_all_primes`, `adelic_coordinate_decay`, and
`adelic_center_growth`. Depends **only** on `PartILogarithmModel`. -/
theorem theorem_B (M : PartILogarithmModel)
    (hO : M.inputs.openaiPi2026_separatedWeightDeterminant)
    (hC : M.inputs.chudnovsky2026_packetInterpolation) :
    M.rationalAdelicProductBound ∧
    M.generalAdelicProductBound ∧
    M.ridoutForPi ∧
    M.noNonCoordinateExclusions ∧
    M.muPadicLogA = 2 :=
  M.hTheoremB_core hO hC
    (fun p hp => by
      have h := padic_convergence_radii_all_primes p hp
      exact ⟨h.2.2.1, h.2.2.2.2.2.1⟩)
    (fun n γ₀ β₀ A θ hA hθ hmargin => adelic_coordinate_decay n γ₀ β₀ A θ hA hθ hmargin)
    (fun n a β₀ A θ hA hθ hmargin => adelic_center_growth n a β₀ A θ hA hθ hmargin)

/-- **Theorem C** (Section 4 — Theorems 4.1, 4.2, and 4.5, Corollary 4.9, and Proposition 4.10):
Noncommutative rank small-return counts `D(1) = n - ncrk(ℳ)`, homogeneous and uniform
covering exponents with `κ(L) = 1 / ω(Lᵀ)`, Harder–Narasimhan successive-minima
convergence, and the rectangular blow-up formula `b D(a/b) = b n - ncrk(Mat_{a,b}(ℳ))`,
wired to the machine-checked `greedy_matroid_slope_convexity` and
`rectangular_blowup_return_count`.
Depends **only** on `PartILogarithmModel`. -/
theorem theorem_C (M : PartILogarithmModel)
    (hO : M.inputs.openaiPi2026_separatedWeightDeterminant)
    (hC : M.inputs.chudnovsky2026_packetInterpolation)
    (hS : M.inputs.schmidtSchlickewei_sAdicSubspace)
    (hFR : M.inputs.fortinReutenauer_shrunkSubspace) :
    M.pencilSmallReturnCount ∧
    M.pencilHomogeneousAndCoveringExponents ∧
    M.harderNarasimhanSuccessiveMinima ∧
    M.rectangularBlowupFormula :=
  M.hTheoremC_core hO hC hS hFR
    greedy_matroid_slope_convexity.1
    (fun n m l a b M_pen hb => by
      have h := rectangular_blowup_return_count M_pen a b hb
      exact ⟨fun V => (h.1 V).2.2, fun X => (h.2 X).2.2⟩)

/-- **Theorem D** (Section 5 — Theorems 5.2, 5.3, and 5.4, and Proposition 5.8):
Galois-equivariant slope theorem with `D_v`-stable flags, conjugate logarithms over
totally real and CM fields, transposition via Mahler transference, and free archimedean
period direction `2πi T` for real pencils involving `π / √d` and `arg(α_j) / √d`,
wired to `galois_period_direction_exclusion` and `mahler_transference_dual_exponent`.
Depends **only** on `PartILogarithmModel`. -/
theorem theorem_D (M : PartILogarithmModel)
    (hO : M.inputs.openaiPi2026_separatedWeightDeterminant)
    (hC : M.inputs.chudnovsky2026_packetInterpolation)
    (hS : M.inputs.schmidtSchlickewei_sAdicSubspace)
    (hM : M.inputs.mahler1939_transference) :
    M.galoisEquivariantSlopeTheorem ∧
    M.conjugateLogarithmsRealAndCM ∧
    M.transposeDualSlopeTheorem ∧
    M.freeArchimedeanPeriodDirection :=
  M.hTheoremD_core hO hC hS hM
    galois_period_direction_exclusion.1
    (fun _ w => galois_period_direction_exclusion.2.1 w)
    (fun β μ C lam hβ hC hlam hlim =>
      (mahler_transference_dual_exponent (K := ℚ) (U := ℚ) (W := ℚ) ⊥ ⊥ β hβ).2.2.2.2
        μ C lam hC hlam hlim)

/-! ### Part II Headline Theorems (Depend ONLY on `PartIIVojtaSieveModel`) -/

/-- **Theorem E** (Section 6 — Theorems 6.1 and 6.6, Proposition 6.7, and Corollary 6.8):
Short-interval radical-quotient spacing, weighted total-variation convergence on the
complete `k`-fold prime-power record with error `O_ε(B^ε (B^{u + (1 - u)/k} + B^{K u}))`,
`k`-free density with error `O_ε(B^{1/k + ε})`, and exact profinite/translated moment
thresholds, wired to `short_interval_sieve_exponents`.
Depends **only** on `PartIIVojtaSieveModel`. -/
theorem theorem_E (M : PartIIVojtaSieveModel)
    (hV : M.inputs.openaiVojta2026_theoremA)
    (hH : M.inputs.hironaka1964_embeddedResolution) :
    M.shortIntervalRadicalSpacing ∧
    M.weightedTVCompleteRecord ∧
    M.shortIntervalKFreeDensity ∧
    M.profiniteAndTranslatedMomentThresholds ∧
    (∀ k : ℕ, 2 ≤ k → M.kFreeErrorExponent k = 1 / (k : ℝ)) :=
  M.hTheoremE_core hV hH
    (fun k hk => (short_interval_sieve_exponents k hk 1 le_rfl).1)
    (fun k hk => (short_interval_sieve_exponents k hk 1 le_rfl).2.2.1)
    (fun k hk => (short_interval_sieve_exponents k hk 1 le_rfl).2.2.2.1)

/-- **Theorem F** (Section 7 — Theorems 7.4, 7.7, and 7.8, and Corollary 7.9):
Uniform moving-coefficient contact spacing for `L_S(F, t)`, multivariate tail and profinite
moment bounds, total variation on the complete record with error `O_ε(B^{-1 + 1/k + ε})`,
and arbitrary-degree multivariate and simultaneous `k`-free polynomial sieve with error
`O_ε(B^{D - 1 + 1/k + ε})`, wired to `multivariate_sieve_error_exponent`,
`localEvalDepth_mul`, and `schwartz_zippel_box_bound`.
Depends **only** on `PartIIVojtaSieveModel`. -/
theorem theorem_F (M : PartIIVojtaSieveModel)
    (hV : M.inputs.openaiVojta2026_theoremA)
    (hH : M.inputs.hironaka1964_embeddedResolution) :
    M.uniformMovingCoefficientSpacing ∧
    M.multivariateTailAndProfiniteMoments ∧
    M.multivariateTotalVariationCompleteRecord ∧
    M.arbitraryDegreeMultivariateKFreeSieve ∧
    (∀ D k : ℕ, 2 ≤ k → M.multivariateBoxErrorExponent D k = (D : ℝ) - 1 + 1 / (k : ℝ)) :=
  M.hTheoremF_core hV hH
    (fun D k hk => (multivariate_sieve_error_exponent D k hk).2.1)
    (fun p _ _ F₁ F₂ x h₁ h₂ => localEvalDepth_mul p F₁ F₂ x h₁ h₂)
    (fun r d B hr => schwartz_zippel_box_bound r d B hr)

end AdelicLogarithmsAndKFreeSieves
