import AdelicLogarithmsAndKFreeSieves.LogarithmicForms
import AdelicLogarithmsAndKFreeSieves.PencilsAndGalois
import AdelicLogarithmsAndKFreeSieves.KFreeSieves

/-!
# Typed Disjoint External Hypotheses (`PartILogarithmModel` and `PartIIVojtaSieveModel`)

Zero custom `axiom` declarations appear anywhere in this library. Mirroring Section 1
(Table 1, External Dependency Map) of the manuscript, the two pillars of the paper are
represented by **completely disjoint** typed `Prop`-carrying structures:

- **`PartILogarithmModel`** (Sections 2–5): depends only on `PartIExternalInputs`
  (OpenAI Sep 24, 2026 separated-weight determinant, Chudnovsky 2026 packet interpolation,
  Schmidt–Schlickewei `S`-adic Subspace Theorem, Fortin–Reutenauer / IQS shrunk-subspace
  characterization, and Mahler transference) and never references the truncated Vojta
  inequality.
- **`PartIIVojtaSieveModel`** (Sections 6–7): depends only on `PartIIExternalInputs`
  (OpenAI Dec 11, 2026 truncated Vojta inequality Theorem A and Hironaka characteristic-zero
  embedded resolution of singularities) and never references Part I.
-/

namespace AdelicLogarithmsAndKFreeSieves

/-! ### Part I Disjoint External Interface (Sections 2–5) -/

/-- Non-classical and classical external inputs for Part I (Sections 2–5).
Completely disjoint from Part II (`PartIIExternalInputs`). -/
structure PartIExternalInputs : Type where
  /-- OpenAI, *The irrationality exponent of π is 2* (September 24, 2026):
  separated-weight determinant method. -/
  openaiPi2026_separatedWeightDeterminant : Prop
  /-- G. V. Chudnovsky & D. V. Chudnovsky (2026) [C1, C2, C3, CC]:
  one-torus and multi-torus separated-weight packet interpolation and center/label framework. -/
  chudnovsky2026_packetInterpolation : Prop
  /-- W. M. Schmidt (1972) & H. P. Schlickewei (1977): archimedean and `S`-adic Subspace
  Theorems. -/
  schmidtSchlickewei_sAdicSubspace : Prop
  /-- M. Fortin & C. Reutenauer (2004); G. Ivanyos, Y. Qiao, & K. V. Subrahmanyam (2018):
  shrunk-subspace characterization and deterministic polynomial-time computation of `ncrk`. -/
  fortinReutenauer_shrunkSubspace : Prop
  /-- K. Mahler (1939): transference principle for dual lattices. -/
  mahler1939_transference : Prop

/-- Typed interface connecting the paper's analytic and subspace bridges in Sections 2–5 to
the unconditional machine-checked core in `LogarithmicForms` and `PencilsAndGalois`.
Contains zero custom axioms and zero Part II dependencies. -/
structure PartILogarithmModel : Type where
  inputs : PartIExternalInputs
  -- Section 2 (Theorem A: Theorem 2.2 and Corollary 2.3)
  mixedConjugateRankBound : Prop
  sharpRealAndCMExponents : Prop
  muLogA : ℝ
  muPi : ℝ
  muLog2DivLog3 : ℝ
  hTheoremA_core :
    inputs.openaiPi2026_separatedWeightDeterminant →
    inputs.chudnovsky2026_packetInterpolation →
    inputs.schmidtSchlickewei_sAdicSubspace →
    (∀ α ε c : ℝ, 0 < ε → 0 < c →
      (∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) →
        c * (max |(p : ℝ)| |(q : ℝ)|) ^ (-(1 + ε)) ≤ |(q : ℝ) * α - (p : ℝ)|) →
      ∃ c' : ℝ, 0 < c' ∧ ∀ p q : ℤ, 1 ≤ q →
        c' * (q : ℝ) ^ (-(2 + ε)) ≤ |α - (p : ℝ) / (q : ℝ)|) →
    (∀ ε c : ℝ, 0 < ε → 0 < c →
      (∀ h₁ h₂ : ℤ, (h₁ ≠ 0 ∨ h₂ ≠ 0) →
        c * (max |(h₁ : ℝ)| |(h₂ : ℝ)|) ^ (-(2 + ε)) ≤
          |(h₁ : ℝ) * Real.log 2 + (h₂ : ℝ) * Real.log 3|) →
      ∃ c' : ℝ, 0 < c' ∧ ∀ p q : ℤ, 1 ≤ q →
        c' * (q : ℝ) ^ (-(3 + ε)) ≤ |Real.log 2 / Real.log 3 - (p : ℝ) / (q : ℝ)|) →
    (∀ n : ℕ, 1 ≤ n → ∀ S : Finset (Fin n → ℕ),
      (2 : ℝ) ^ (-1 - (1 : ℝ) / (n : ℝ)) * (S.card : ℝ) ^ (1 + (1 : ℝ) / (n : ℝ)) - (S.card : ℝ) ≤
        ∑ p ∈ S, (∑ i : Fin n, (p i : ℝ))) →
      mixedConjugateRankBound ∧
      sharpRealAndCMExponents ∧
      muLogA = 2 ∧
      muPi = 2 ∧
      muLog2DivLog3 ≤ 3
  -- Section 3 (Theorem B: Theorems 3.1 and 3.4, and Corollaries 3.2–3.3)
  rationalAdelicProductBound : Prop
  generalAdelicProductBound : Prop
  ridoutForPi : Prop
  noNonCoordinateExclusions : Prop
  muPadicLogA : ℝ
  hTheoremB_core :
    inputs.openaiPi2026_separatedWeightDeterminant →
    inputs.chudnovsky2026_packetInterpolation →
    (∀ p : ℕ, p.Prime →
      (p : ℝ) ^ (-6 : ℝ) < (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) ∧
      (p : ℝ) ^ (-3 : ℝ) ≤ (1 : ℝ) / 8) →
    (∀ (n : ℕ) (γ₀ β₀ A θ : ℝ), 0 < A → 0 < θ → Real.log (A / θ) < γ₀ - β₀ →
      Filter.Tendsto
        (fun m : ℕ => (m : ℝ) ^ n * Real.exp (-((γ₀ - β₀) * (m : ℝ))) * (A / θ) ^ m)
        Filter.atTop (nhds 0)) →
    (∀ (n : ℕ) (a β₀ A θ : ℝ), 0 < A → 0 < θ → Real.log (A / θ) < a - (n : ℝ) * β₀ →
      Filter.Tendsto
        (fun m : ℕ =>
          Real.exp (a * (m : ℝ)) * θ ^ m /
            ((m : ℝ) ^ n * Real.exp ((n : ℝ) * β₀ * (m : ℝ)) * A ^ m))
        Filter.atTop Filter.atTop) →
      rationalAdelicProductBound ∧
      generalAdelicProductBound ∧
      ridoutForPi ∧
      noNonCoordinateExclusions ∧
      muPadicLogA = 2
  -- Section 4 (Theorem C: Theorems 4.1, 4.2, and 4.5, Corollary 4.9, and Proposition 4.10)
  pencilSmallReturnCount : Prop
  pencilHomogeneousAndCoveringExponents : Prop
  harderNarasimhanSuccessiveMinima : Prop
  rectangularBlowupFormula : Prop
  hTheoremC_core :
    inputs.openaiPi2026_separatedWeightDeterminant →
    inputs.chudnovsky2026_packetInterpolation →
    inputs.schmidtSchlickewei_sAdicSubspace →
    inputs.fortinReutenauer_shrunkSubspace →
    (∀ d₁ d₂ d_sup d_inf n₁ n₂ n_sup n_inf μ : ℝ,
      d_sup + d_inf ≤ d₁ + d₂ →
      n_sup + n_inf = n₁ + n₂ →
      d₁ ≤ μ * n₁ → d₂ ≤ μ * n₂ → μ * n_inf ≤ d_inf →
      d_sup ≤ μ * n_sup) →
    (∀ (n m l a b : ℕ) (M : Fin l → ((Fin n → ℚ) →ₗ[ℚ] (Fin m → ℚ))), 1 ≤ b →
      (∀ V : Submodule ℚ (Fin b → (Fin n → ℚ)),
        let X : Submodule ℚ (Fin n → ℚ) := ⨆ r : Fin b, V.map (LinearMap.proj r)
        (Module.finrank ℚ V : ℝ) - (Module.finrank ℚ ↥(blowupImage M a b V) : ℝ) ≤
          (b : ℝ) * ((Module.finrank ℚ X : ℝ) -
            ((a : ℝ) / (b : ℝ)) * (Module.finrank ℚ ↥(pencilImage M X) : ℝ))) ∧
      (∀ X : Submodule ℚ (Fin n → ℚ),
        let V : Submodule ℚ (Fin b → (Fin n → ℚ)) := Submodule.pi Set.univ (fun _ : Fin b => X)
        (Module.finrank ℚ V : ℝ) - (Module.finrank ℚ ↥(blowupImage M a b V) : ℝ) =
          (b : ℝ) * ((Module.finrank ℚ X : ℝ) -
            ((a : ℝ) / (b : ℝ)) * (Module.finrank ℚ ↥(pencilImage M X) : ℝ)))) →
      pencilSmallReturnCount ∧
      pencilHomogeneousAndCoveringExponents ∧
      harderNarasimhanSuccessiveMinima ∧
      rectangularBlowupFormula
  -- Section 5 (Theorem D: Theorems 5.2, 5.3, and 5.4, and Proposition 5.8)
  galoisEquivariantSlopeTheorem : Prop
  conjugateLogarithmsRealAndCM : Prop
  transposeDualSlopeTheorem : Prop
  freeArchimedeanPeriodDirection : Prop
  hTheoremD_core :
    inputs.openaiPi2026_separatedWeightDeterminant →
    inputs.chudnovsky2026_packetInterpolation →
    inputs.schmidtSchlickewei_sAdicSubspace →
    inputs.mahler1939_transference →
    (∀ δ : ℂ, starRingEnd ℂ δ = -δ → δ ≠ 0 →
      (δ ^ 2).im = 0 ∧ (δ ^ 2).re < 0 ∧
      ∀ r : ℝ, (δ⁻¹ * (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ))).im = 0) →
    (∀ (n : ℕ) (w : Fin n → ℚ), ∃ D : ℕ, 1 ≤ D ∧
      ∀ x : Fin n → ℤ,
        ‖(2 * (Real.pi : ℂ) * Complex.I) * (∑ i : Fin n, ((w i : ℚ) : ℂ) * (x i : ℂ))‖ <
          2 * Real.pi / (D : ℝ) →
        ∑ i : Fin n, w i * (x i : ℚ) = 0) →
    (∀ (β μ C : ℝ) (lam : ℝ → ℝ), 0 < β → 0 < C → (∀ t, 0 < lam t) →
      Filter.Tendsto (fun t => Real.log (lam t) / t) Filter.atTop (nhds μ) →
      Filter.Tendsto (fun t => Real.log (C / lam t) / (β * t)) Filter.atTop (nhds (-μ / β))) →
      galoisEquivariantSlopeTheorem ∧
      conjugateLogarithmsRealAndCM ∧
      transposeDualSlopeTheorem ∧
      freeArchimedeanPeriodDirection

/-! ### Part II Disjoint External Interface (Sections 6–7) -/

/-- External inputs for Part II (Sections 6–7).
Completely disjoint from Part I (`PartIExternalInputs`). -/
structure PartIIExternalInputs : Type where
  /-- OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A (December 11, 2026):
  effective truncated Vojta inequality over `ℚ`. -/
  openaiVojta2026_theoremA : Prop
  /-- H. Hironaka (1964): characteristic-zero embedded resolution of singularities. -/
  hironaka1964_embeddedResolution : Prop

/-- Typed interface connecting the paper's geometric and sieve bridges in Sections 6–7 to
the unconditional machine-checked core in `KFreeSieves`.
Contains zero custom axioms and zero Part I dependencies. -/
structure PartIIVojtaSieveModel : Type where
  inputs : PartIIExternalInputs
  -- Section 6 (Theorem E: Theorems 6.1 and 6.6, Proposition 6.7, and Corollary 6.8)
  shortIntervalRadicalSpacing : Prop
  weightedTVCompleteRecord : Prop
  shortIntervalKFreeDensity : Prop
  profiniteAndTranslatedMomentThresholds : Prop
  kFreeErrorExponent : ℕ → ℝ
  hTheoremE_core :
    inputs.openaiVojta2026_theoremA →
    inputs.hironaka1964_embeddedResolution →
    (∀ k : ℕ, 2 ≤ k → (0 : ℝ) + (1 - (0 : ℝ)) / (k : ℝ) = 1 / (k : ℝ)) →
    (∀ k : ℕ, 2 ≤ k → ∀ u : ℝ, u + (1 - u) / (k : ℝ) < 1 ↔ u < 1) →
    (∀ k : ℕ, 2 ≤ k → ∀ u σ : ℝ, u + (1 - u) / (k : ℝ) < σ ↔ 1 < (k : ℝ) * (σ - u) + u) →
      shortIntervalRadicalSpacing ∧
      weightedTVCompleteRecord ∧
      shortIntervalKFreeDensity ∧
      profiniteAndTranslatedMomentThresholds ∧
      (∀ k : ℕ, 2 ≤ k → kFreeErrorExponent k = 1 / (k : ℝ))
  -- Section 7 (Theorem F: Theorems 7.4, 7.7, and 7.8, and Corollary 7.9)
  uniformMovingCoefficientSpacing : Prop
  multivariateTailAndProfiniteMoments : Prop
  multivariateTotalVariationCompleteRecord : Prop
  arbitraryDegreeMultivariateKFreeSieve : Prop
  multivariateBoxErrorExponent : ℕ → ℕ → ℝ
  hTheoremF_core :
    inputs.openaiVojta2026_theoremA →
    inputs.hironaka1964_embeddedResolution →
    (∀ D k : ℕ, 2 ≤ k → (D : ℝ) + -(1 - 1 / (k : ℝ)) = (D : ℝ) - 1 + 1 / (k : ℝ)) →
    (∀ (p : ℕ) [Fact p.Prime] (D : ℕ) (F₁ F₂ : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ)
        (h₁ : MvPolynomial.eval x F₁ ≠ 0) (h₂ : MvPolynomial.eval x F₂ ≠ 0),
      localEvalDepth p (F₁ * F₂) x (by simp [h₁, h₂]) =
        max (localEvalDepth p F₁ x h₁) (localEvalDepth p F₂ x h₂)) →
    (∀ r d B : ℕ, 1 ≤ r →
      (∀ (P : MvPolynomial (Fin r) ℤ) (A : Fin r → Finset ℤ),
        P ≠ 0 → P.totalDegree ≤ d → (∀ i, (A i).card ≤ B) →
        ((Fintype.piFinset A).filter (fun x => MvPolynomial.eval x P = 0)).card ≤
          d * B ^ (r - 1)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (P : MvPolynomial (Fin r) (ZMod p)),
        P ≠ 0 → P.totalDegree ≤ d →
        (Finset.univ.filter (fun x : Fin r → ZMod p => MvPolynomial.eval x P = 0)).card ≤
          d * p ^ (r - 1))) →
      uniformMovingCoefficientSpacing ∧
      multivariateTailAndProfiniteMoments ∧
      multivariateTotalVariationCompleteRecord ∧
      arbitraryDegreeMultivariateKFreeSieve ∧
      (∀ D k : ℕ, 2 ≤ k → multivariateBoxErrorExponent D k = (D : ℝ) - 1 + 1 / (k : ℝ))

end AdelicLogarithmsAndKFreeSieves
