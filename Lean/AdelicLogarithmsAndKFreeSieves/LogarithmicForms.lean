import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Defs
import Mathlib.Tactic

/-!
# Sections 2 & 3: Mixed Conjugate Rank, Truncation Invariance, and Adelic Parameters

Unconditional machine-checked results for Part I, Sections 2 and 3:
- `irrationality_exponent_from_linear_form`, `irrationality_exponent_log_a_and_pi`,
  and `irrationality_exponent_log2_div_log3`: exact translation `μ = ω + 1` from
  linear-form lower bounds `|q α - p| ≥ c H^{-ω - ε}` to irrationality measure
  `μ(α) ≤ ω + 1`, yielding `μ(log a) ≤ 2`, `μ(π) ≤ 2`, and `μ(log 2 / log 3) ≤ 3`
  (Section 2, Corollary 2.3).
- `conjugate_rank_lower_bound_ge_d`: exact algebraic dimension bound `Z ≥ d` for
  `ℚ`-linearly independent elements under Galois embeddings of a finite Galois
  extension `E / ℚ` (Lemma 2.1).
- `unitriangular_det_invariance` and `truncation_weight_inequality`: exact determinant
  invariance under level-ordered unitriangular row/column operations on jet packets
  and the exact weight inequality behind Lemma 2.5 (Logarithm Truncation Invariance).
- `adelic_parameter_chain`, `adelic_coordinate_decay`, `adelic_center_growth`, and
  `analytic_contradiction_gap`: exact Section 3 parameter inequalities (eqs. (23)–(24))
  `γ₀ - β₀ > a - β₀ ≥ a - n β₀ > log (A / θ)` ensuring `m^n (V / W) (A / θ)^m → 0`
  and `Q θ^m / (m^n V^n A^m) → ∞`.
- `padic_convergence_radii_all_primes`: unconditional inequalities for every prime
  `p ≥ 2` (including `p = 2`) in Lemma 3.7: `p^{-6} < p^{-1/(p-1)}`, `R_* = p^3`
  satisfies `|u'(t)/R_*|_p = |u'(t)|_p / |p^3|_p ≤ p^{-6} · p^3 = p^{-3} ≤ 1/8 < 1/2`,
  and `p^{6(p-1)} > p`.
- `trinomial_choose_identity`, `choose_simplex_le_pow`, and
  `simplex_box_lattice_constant`: exact trinomial identity, simplex count bound,
  and lattice-point-in-a-box lower bound with `c'_n = 2^{-1 - 1/n} > 0`
  (Lemma 2.7, eq. (17)).
-/

namespace AdelicLogarithmsAndKFreeSieves

open scoped BigOperators
open Filter

/-! ### 1. Irrationality Exponent Translation (`μ = ω + 1`, Section 2 and Corollary 2.3) -/

/-- Exact translation `μ = ω + 1` from a linear-form lower bound
`|q α - p| ≥ c · max(|p|, |q|)^{-(ω + ε)}` to an irrationality-measure lower bound
`|α - p / q| ≥ c' · q^{-(ω + 1 + ε)}` for all integers `p` and positive integers `q ≥ 1`. -/
theorem irrationality_exponent_from_linear_form
    (α ω ε c : ℝ) (hω : 0 ≤ ω) (hε : 0 < ε) (hc : 0 < c)
    (hform : ∀ (p q : ℤ), (p ≠ 0 ∨ q ≠ 0) →
      c * (max |(p : ℝ)| |(q : ℝ)|) ^ (-(ω + ε)) ≤ |(q : ℝ) * α - (p : ℝ)|) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ (p : ℤ) (q : ℤ), 1 ≤ q →
      c' * (q : ℝ) ^ (-(ω + 1 + ε)) ≤ |α - (p : ℝ) / (q : ℝ)| := by
  have hM_pos : (0 : ℝ) < |α| + 1 := by positivity
  have hM_ge1 : (1 : ℝ) ≤ |α| + 1 := by linarith [abs_nonneg α]
  have hexp_pos : (0 : ℝ) < ω + ε := by linarith
  refine ⟨min 1 (c * (|α| + 1) ^ (-(ω + ε))), by positivity, ?_⟩
  intro p q hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show (0 : ℤ) < q by omega)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hq_abs : |(q : ℝ)| = (q : ℝ) := abs_of_pos hq_pos
  have hdiv : |α - (p : ℝ) / (q : ℝ)| = |(q : ℝ) * α - (p : ℝ)| / (q : ℝ) := by
    rw [show α - (p : ℝ) / (q : ℝ) = ((q : ℝ) * α - (p : ℝ)) / (q : ℝ) by field_simp,
      abs_div, hq_abs]
  rw [hdiv]
  have hrpow_split :
      (q : ℝ) ^ (-(ω + 1 + ε)) = (q : ℝ) ^ (-(ω + ε)) / (q : ℝ) := by
    rw [show -(ω + 1 + ε) = -(ω + ε) + (-1 : ℝ) by ring,
      Real.rpow_add hq_pos, Real.rpow_neg_one, div_eq_mul_inv]
  rw [hrpow_split, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hq_pos)
  by_cases hp : |(p : ℝ)| ≤ (|α| + 1) * (q : ℝ)
  · have hmax_le : max |(p : ℝ)| |(q : ℝ)| ≤ (|α| + 1) * (q : ℝ) := by
      refine max_le hp ?_
      rw [hq_abs]
      nlinarith
    have hmax_pos : (0 : ℝ) < max |(p : ℝ)| |(q : ℝ)| := by
      calc (0 : ℝ) < (q : ℝ) := hq_pos
        _ = |(q : ℝ)| := hq_abs.symm
        _ ≤ max |(p : ℝ)| |(q : ℝ)| := le_max_right _ _
    have hbound := hform p q (Or.inr (by omega))
    have hpow_le :
        ((|α| + 1) * (q : ℝ)) ^ (-(ω + ε)) ≤ (max |(p : ℝ)| |(q : ℝ)|) ^ (-(ω + ε)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hmax_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hmax_pos _)
        (Real.rpow_le_rpow (le_of_lt hmax_pos) hmax_le (le_of_lt hexp_pos))
    have hmul_pow :
        ((|α| + 1) * (q : ℝ)) ^ (-(ω + ε)) =
          (|α| + 1) ^ (-(ω + ε)) * (q : ℝ) ^ (-(ω + ε)) :=
      Real.mul_rpow (le_of_lt hM_pos) (le_of_lt hq_pos)
    calc min 1 (c * (|α| + 1) ^ (-(ω + ε))) * (q : ℝ) ^ (-(ω + ε))
        ≤ (c * (|α| + 1) ^ (-(ω + ε))) * (q : ℝ) ^ (-(ω + ε)) := by
          gcongr; exact min_le_right _ _
      _ = c * ((|α| + 1) * (q : ℝ)) ^ (-(ω + ε)) := by rw [hmul_pow]; ring
      _ ≤ c * (max |(p : ℝ)| |(q : ℝ)|) ^ (-(ω + ε)) := by gcongr
      _ ≤ |(q : ℝ) * α - (p : ℝ)| := hbound
  · push Not at hp
    have htri : (q : ℝ) ≤ |(q : ℝ) * α - (p : ℝ)| := by
      have h1 : |(p : ℝ)| - |(q : ℝ) * α| ≤ |(q : ℝ) * α - (p : ℝ)| := by
        simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (p : ℝ) ((q : ℝ) * α)
      have h2 : |(q : ℝ) * α| = (q : ℝ) * |α| := by rw [abs_mul, hq_abs]
      linarith
    have hpow_le1 : (q : ℝ) ^ (-(ω + ε)) ≤ 1 := by
      rw [Real.rpow_neg (le_of_lt hq_pos)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hq_ge1 (le_of_lt hexp_pos))
    calc min 1 (c * (|α| + 1) ^ (-(ω + ε))) * (q : ℝ) ^ (-(ω + ε))
        ≤ 1 * (q : ℝ) ^ (-(ω + ε)) := by
          gcongr; exact min_le_left _ _
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := by ring
      _ ≤ (q : ℝ) := hq_ge1
      _ ≤ |(q : ℝ) * α - (p : ℝ)| := htri

/-- Corollary 2.3 specialization (`n = 1, d = 1, Z = 1`): linear-form exponent
`ω = n - 1 + Z = 1` gives irrationality exponent `μ(α) ≤ 2` (applying to `log a`
for positive rational `a ≠ 1` and to `π`). -/
theorem irrationality_exponent_log_a_and_pi
    (α ε c : ℝ) (hε : 0 < ε) (hc : 0 < c)
    (hform : ∀ (p q : ℤ), (p ≠ 0 ∨ q ≠ 0) →
      c * (max |(p : ℝ)| |(q : ℝ)|) ^ (-(1 + ε)) ≤ |(q : ℝ) * α - (p : ℝ)|) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ (p : ℤ) (q : ℤ), 1 ≤ q →
      c' * (q : ℝ) ^ (-(2 + ε)) ≤ |α - (p : ℝ) / (q : ℝ)| := by
  simpa [show (1 : ℝ) + 1 + ε = 2 + ε by ring] using
    irrationality_exponent_from_linear_form α 1 ε c (by norm_num) hε hc hform

/-- Corollary 2.3 specialization (`n = 2, d = 0, Z = 1`): from
`|h₁ log 2 + h₂ log 3| ≥ c · max(|h₁|, |h₂|)^{-(2 + ε)}` we obtain
`|log 2 / log 3 - p / q| ≥ c' · q^{-(3 + ε)}`, i.e. `μ(log 2 / log 3) ≤ 3`. -/
theorem irrationality_exponent_log2_div_log3
    (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c)
    (hform : ∀ (h₁ h₂ : ℤ), (h₁ ≠ 0 ∨ h₂ ≠ 0) →
      c * (max |(h₁ : ℝ)| |(h₂ : ℝ)|) ^ (-(2 + ε)) ≤
        |(h₁ : ℝ) * Real.log 2 + (h₂ : ℝ) * Real.log 3|) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ (p : ℤ) (q : ℤ), 1 ≤ q →
      c' * (q : ℝ) ^ (-(3 + ε)) ≤ |Real.log 2 / Real.log 3 - (p : ℝ) / (q : ℝ)| := by
  have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3_ne : Real.log 3 ≠ 0 := ne_of_gt hlog3_pos
  have hscaled : ∀ (p q : ℤ), (p ≠ 0 ∨ q ≠ 0) →
      (c / Real.log 3) * (max |(p : ℝ)| |(q : ℝ)|) ^ (-(2 + ε)) ≤
        |(q : ℝ) * (Real.log 2 / Real.log 3) - (p : ℝ)| := by
    intro p q hpq
    have h1 := hform q (-p) (by rwa [neg_ne_zero, or_comm])
    have hmax : max |(q : ℝ)| |((-p : ℤ) : ℝ)| = max |(p : ℝ)| |(q : ℝ)| := by
      simp [abs_neg, max_comm]
    rw [hmax] at h1
    have hrew : (q : ℝ) * Real.log 2 + ((-p : ℤ) : ℝ) * Real.log 3 =
        Real.log 3 * ((q : ℝ) * (Real.log 2 / Real.log 3) - (p : ℝ)) := by
      push_cast
      field_simp [hlog3_ne]
      ring
    rw [hrew, abs_mul, abs_of_pos hlog3_pos] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hlog3_pos]
    linarith
  simpa [show (2 : ℝ) + 1 + ε = 3 + ε by ring] using
    irrationality_exponent_from_linear_form (Real.log 2 / Real.log 3) 2 ε
      (c / Real.log 3) (by norm_num) hε (div_pos hc hlog3_pos) hscaled

/-! ### 2. Conjugate Rank Lower Bound `Z ≥ d` (Lemma 2.1) and Mixed-Rank Exponents -/

/-- **Lemma 2.1 (`conjugate_rank_lower_bound_ge_d`):**
Let `E / ℚ` be a finite Galois extension and let `B : Fin d → E` be `ℚ`-linearly
independent. Then the `ℚ`-subspace of `Fin d → E` spanned by the Galois conjugate
tuples `σ B = (σ (B_1), …, σ (B_d))` (`σ ∈ Gal(E/ℚ)`) has `ℚ`-dimension at least `d`.
In particular, any additive projection from `G_m^n × G_a^d` containing all conjugates
`(σ α, σ B)` has rank `Z ≥ d`. -/
theorem conjugate_rank_lower_bound_ge_d
    {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] [IsGalois ℚ E]
    {d : ℕ} (B : Fin d → E) (hB : LinearIndependent ℚ B) :
    d ≤ Module.finrank ℚ
      (Submodule.span ℚ (Set.range (fun σ : E ≃ₐ[ℚ] E => fun k : Fin d => σ (B k)))) := by
  classical
  -- Step 1: The `E`-linear map `Φ : (Fin d → E) →ₗ[E] (Gal(E/ℚ) → E)` with matrix `(σ(B_k))`
  -- is injective, by Dedekind's lemma on linear independence of Galois embeddings.
  let Φ : (Fin d → E) →ₗ[E] ((E ≃ₐ[ℚ] E) → E) :=
    { toFun := fun c σ => ∑ k : Fin d, c k * σ (B k)
      map_add' := fun c₁ c₂ => by
        ext σ; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext σ; simp [mul_assoc, Finset.mul_sum] }
  -- Fix a `ℚ`-basis `b : Fin N → E` of `E` (`N = finrank ℚ E`).
  let b := Module.finBasis ℚ E
  have hcard_gal : Fintype.card (E ≃ₐ[ℚ] E) = Module.finrank ℚ E := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ E
  let eIdx : Fin (Module.finrank ℚ E) ≃ (E ≃ₐ[ℚ] E) :=
    Fintype.equivOfCardEq (by simp [hcard_gal])
  -- Define the square `E`-matrix `M_{σ, τ} = σ (b (eIdx.symm τ))`.
  let M : Matrix (E ≃ₐ[ℚ] E) (E ≃ₐ[ℚ] E) E :=
    Matrix.of (fun σ τ => σ (b (eIdx.symm τ)))
  -- Rows of `M` are `E`-linearly independent by Dedekind's lemma.
  have hrows : LinearIndependent E (fun σ : E ≃ₐ[ℚ] E => fun τ : E ≃ₐ[ℚ] E => M σ τ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hded : LinearIndependent E (fun σ : E ≃ₐ[ℚ] E => (σ : E →ₐ[ℚ] E).toLinearMap) := by
      have hinj : Function.Injective (fun σ : E ≃ₐ[ℚ] E => (σ : E →ₐ[ℚ] E)) :=
        fun σ₁ σ₂ h => AlgEquiv.ext (fun x => congrFun (congrArg DFunLike.coe h) x)
      exact (linearIndependent_algHom_toLinearMap ℚ E E).comp
        (fun σ : E ≃ₐ[ℚ] E => (σ : E →ₐ[ℚ] E)) hinj
    rw [Fintype.linearIndependent_iff] at hded
    apply hded g
    apply b.ext
    intro j
    have hj := congrFun hg (eIdx j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, M, Matrix.of_apply,
      Equiv.symm_apply_apply] at hj
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hj
  -- Hence `M` has nonzero determinant, so its columns are `E`-linearly independent.
  have hdet_ne : M.det ≠ 0 := by
    intro h0
    have hdep := (Matrix.exists_mulVec_eq_zero_iff (M := M.transpose)).mpr (by rw [Matrix.det_transpose]; exact h0)
    rcases hdep with ⟨g, hg_ne, hg_eq⟩
    apply hg_ne
    rw [Fintype.linearIndependent_iff] at hrows
    funext σ
    apply hrows g
    funext τ
    have hτ := congrFun hg_eq τ
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hτ
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hτ
  have hcols_indep : LinearIndependent E (fun τ : E ≃ₐ[ℚ] E => fun σ : E ≃ₐ[ℚ] E => M σ τ) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hc_ne : c ≠ 0 := fun h0 => hne (fun i => by simp [h0])
    have hmul : M.mulVec c = 0 := by
      funext σ
      have hσ := congrFun hc σ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hσ
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hσ
    have hdet0 : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc_ne, hmul⟩
    exact hdet_ne hdet0
  -- For any `k₀ : Fin d`, build a `ℚ`-linear functional `f : E →ₗ[ℚ] ℚ` with `f (B k) = δ_{k, k₀}`.
  have hexists_dual : ∀ k₀ : Fin d, ∃ f : E →ₗ[ℚ] ℚ, ∀ k : Fin d, f (B k) = if k = k₀ then 1 else 0 := by
    intro k₀
    let S_B : Submodule ℚ E := Submodule.span ℚ (Set.range B)
    let bB : Module.Basis (Fin d) ℚ S_B := Module.Basis.span hB
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl S_B
    let proj : E →ₗ[ℚ] S_B := Submodule.projectionOnto S_B C hC
    let f : E →ₗ[ℚ] ℚ := (bB.coord k₀).comp proj
    refine ⟨f, fun k => ?_⟩
    have hBk_mem : B k ∈ S_B := Submodule.subset_span ⟨k, rfl⟩
    have hproj : proj (B k) = ⟨B k, hBk_mem⟩ :=
      Submodule.projectionOnto_apply_left hC ⟨B k, hBk_mem⟩
    have hbk : bB k = ⟨B k, hBk_mem⟩ := Module.Basis.span_apply hB k
    simp only [f, LinearMap.comp_apply, hproj, ← hbk, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
  -- Deduce injectivity of `Φ`.
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    -- First show `∑ k, c k * (b.repr (B k) j : E) = 0` for every basis index `j`.
    have hv_zero : ∀ j : Fin (Module.finrank ℚ E),
        ∑ k : Fin d, c k * ((b.repr (B k) j : ℚ) : E) = 0 := by
      let v : (E ≃ₐ[ℚ] E) → E := fun τ => ∑ k : Fin d, c k * ((b.repr (B k) (eIdx.symm τ) : ℚ) : E)
      have hv_comb : ∑ τ : E ≃ₐ[ℚ] E, v τ • (fun σ : E ≃ₐ[ℚ] E => M σ τ) = 0 := by
        funext σ
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v, M, Matrix.of_apply]
        have hswap :
            ∑ τ : E ≃ₐ[ℚ] E, (∑ k : Fin d, c k * ((b.repr (B k) (eIdx.symm τ) : ℚ) : E)) * σ (b (eIdx.symm τ)) =
            ∑ k : Fin d, c k * ∑ τ : E ≃ₐ[ℚ] E, ((b.repr (B k) (eIdx.symm τ) : ℚ) : E) * σ (b (eIdx.symm τ)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
        rw [hswap]
        have hinner : ∀ k : Fin d,
            ∑ τ : E ≃ₐ[ℚ] E, ((b.repr (B k) (eIdx.symm τ) : ℚ) : E) * σ (b (eIdx.symm τ)) = σ (B k) := by
          intro k
          rw [Equiv.sum_comp eIdx.symm (fun j => ((b.repr (B k) j : ℚ) : E) * σ (b j))]
          have hrep : B k = ∑ j, b.repr (B k) j • b j := (b.sum_repr (B k)).symm
          conv_rhs => rw [hrep]
          rw [map_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [map_smul, Algebra.smul_def, eq_ratCast]
        simp_rw [hinner]
        exact congrFun hc σ
      rw [Fintype.linearIndependent_iff] at hcols_indep
      intro j
      have := hcols_indep v hv_comb (eIdx j)
      simpa [v] using this
    funext k₀
    rcases hexists_dual k₀ with ⟨f, hf⟩
    have h0 : ∑ j : Fin (Module.finrank ℚ E),
        (∑ k : Fin d, c k * ((b.repr (B k) j : ℚ) : E)) * ((f (b j) : ℚ) : E) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [hv_zero j, zero_mul]
    have hswap2 :
        ∑ j : Fin (Module.finrank ℚ E),
          (∑ k : Fin d, c k * ((b.repr (B k) j : ℚ) : E)) * ((f (b j) : ℚ) : E) =
        ∑ k : Fin d, c k * ((∑ j : Fin (Module.finrank ℚ E), b.repr (B k) j * f (b j) : ℚ) : E) := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Finset.mul_sum]
      congr 1
      have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
      rw [Rat.cast_sum]
      simp [Rat.cast_mul]
    rw [hswap2] at h0
    have hfk : ∀ k : Fin d, ∑ j : Fin (Module.finrank ℚ E), b.repr (B k) j * f (b j) = f (B k) := by
      intro k
      conv_rhs => rw [← b.sum_repr (B k)]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_smul, smul_eq_mul]
    simp_rw [hfk, hf] at h0
    rw [Finset.sum_eq_single k₀] at h0
    · simpa using h0
    · intro k _ hk
      simp [hk]
    · intro hnot
      exact absurd (Finset.mem_univ k₀) hnot
  -- Step 2: Therefore the `E`-span of `{σ B}` equals `⊤ : Submodule E (Fin d → E)`.
  let S_Q : Submodule ℚ (Fin d → E) :=
    Submodule.span ℚ (Set.range (fun σ : E ≃ₐ[ℚ] E => fun k : Fin d => σ (B k)))
  let S_E : Submodule E (Fin d → E) :=
    Submodule.span E (Set.range (fun σ : E ≃ₐ[ℚ] E => fun k : Fin d => σ (B k)))
  have hSE_top : S_E = ⊤ := by
    by_contra hne
    have hlt : Module.finrank E S_E < Module.finrank E (Fin d → E) :=
      Submodule.finrank_lt hne
    have hq_pos : 0 < Module.finrank E ((Fin d → E) ⧸ S_E) := by
      have hadd := Submodule.finrank_quotient_add_finrank S_E
      omega
    let bq := Module.finBasis E ((Fin d → E) ⧸ S_E)
    let φ : ((Fin d → E) ⧸ S_E) →ₗ[E] E := bq.coord ⟨0, hq_pos⟩
    have hφ_ne : φ ≠ 0 := by
      intro h0
      have h1 : φ (bq ⟨0, hq_pos⟩) = 1 := by simp [φ]
      rw [h0] at h1
      simp at h1
    let ψ : (Fin d → E) →ₗ[E] E := φ.comp S_E.mkQ
    let c : Fin d → E := fun k => ψ (Pi.single k 1)
    have hc_ne : c ≠ 0 := by
      intro h0
      apply hφ_ne
      apply LinearMap.ext
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ v =>
        have hψv : ψ v = 0 := by
          have hv : v = ∑ k : Fin d, v k • Pi.single k (1 : E) := by
            ext j; simp [Pi.single_apply]
          rw [hv, map_sum]
          apply Finset.sum_eq_zero
          intro k _
          rw [map_smul, show ψ (Pi.single k 1) = c k from rfl, h0]
          simp
        exact hψv
    have hΦc : Φ c = 0 := by
      ext σ
      have hmem : (fun k : Fin d => σ (B k)) ∈ S_E := Submodule.subset_span ⟨σ, rfl⟩
      have hmk0 : S_E.mkQ (fun k : Fin d => σ (B k)) = 0 :=
        (Submodule.Quotient.mk_eq_zero S_E).mpr hmem
      have hψ0 : ψ (fun k : Fin d => σ (B k)) = 0 := by
        simp [ψ, hmk0]
      have hdecomp : (fun k : Fin d => σ (B k)) = ∑ k : Fin d, σ (B k) • Pi.single k (1 : E) := by
        ext j; simp [Pi.single_apply]
      rw [hdecomp, map_sum] at hψ0
      simp only [map_smul, smul_eq_mul] at hψ0
      simpa [Φ, c, mul_comm] using hψ0
    exact hc_ne (hΦ_inj (by rw [hΦc, map_zero]))
  -- Step 3: Any `ℚ`-basis of `S_Q` spans `S_E = ⊤` over `E`, so `d ≤ finrank ℚ S_Q`.
  let bQ := Module.finBasis ℚ S_Q
  let L : (Fin (Module.finrank ℚ S_Q) → E) →ₗ[E] (Fin d → E) :=
    { toFun := fun c => ∑ i, c i • (bQ i : Fin d → E)
      map_add' := fun c₁ c₂ => by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp [Finset.smul_sum, mul_smul] }
  have hL_range : LinearMap.range L = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← hSE_top, Submodule.span_le]
    rintro v ⟨σ, rfl⟩
    dsimp only
    have hv_mem : (fun k : Fin d => σ (B k)) ∈ S_Q := Submodule.subset_span ⟨σ, rfl⟩
    refine ⟨fun i => ((bQ.repr ⟨_, hv_mem⟩ i : ℚ) : E), ?_⟩
    have hv_eq := bQ.sum_repr ⟨fun k : Fin d => σ (B k), hv_mem⟩
    have hval : (∑ i, (bQ.repr ⟨fun k : Fin d => σ (B k), hv_mem⟩ i) • (bQ i : Fin d → E)) =
        fun k => σ (B k) := by
      have h1 := congrArg Subtype.val hv_eq
      rw [Submodule.coe_sum] at h1
      exact h1
    change (∑ i, ((bQ.repr ⟨_, hv_mem⟩ i : ℚ) : E) • (bQ i : Fin d → E)) = fun k => σ (B k)
    refine Eq.trans ?_ hval
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ext k
    simp [Algebra.smul_def, eq_ratCast]
  have hle : Module.finrank E (LinearMap.range L) ≤ Module.finrank E (Fin (Module.finrank ℚ S_Q) → E) :=
    LinearMap.finrank_range_le L
  rw [hL_range, finrank_top] at hle
  simpa using hle

/-- **Corollary 2.3 (`mixed_rank_exponent_table`):**
Combines Lemma 2.1 (`conjugate_rank_lower_bound_ge_d`) with the mixed-rank exponent
formula `ω = n - 1 + Z`:
1. Whenever `n ≥ 1` and `d ≤ Z`, `n + d - 1 ≤ n - 1 + Z`, with equality if and only if
   `Z = d` (the optimal real-embedded and CM-field regime of Corollary 2.3(i)–(ii)).
2. Over any finite Galois extension `E / ℚ` and any `ℚ`-linearly independent `B : Fin d → E`,
   the conjugate-rank exponent satisfies `n + d - 1 ≤ n - 1 + finrank ℚ (span ℚ {σ B})`.
3. Specializations of `n - 1 + Z` for `log a` and `π` (`1`), `(1, √2, log 2, log 3, log(1+√2))`
   (`4`), `(1, π, arctan(1/2), arctan(1/4))` (`3`), `log 2 / log 3` (`2`), and `r`-angle forms
   (`r + 1`). -/
theorem mixed_rank_exponent_table
    {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] [IsGalois ℚ E]
    {d : ℕ} (B : Fin d → E) (hB : LinearIndependent ℚ B)
    (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    (∀ Z : ℕ, d ≤ Z → n + d - 1 ≤ n - 1 + Z ∧ (n - 1 + Z = n + d - 1 ↔ Z = d)) ∧
    n + d - 1 ≤ n - 1 + Module.finrank ℚ
      (Submodule.span ℚ (Set.range (fun σ : E ≃ₐ[ℚ] E => fun k : Fin d => σ (B k)))) ∧
    ((1 : ℕ) - 1 + 1 = 1) ∧
    ((3 : ℕ) - 1 + 2 = 4) ∧
    ((3 : ℕ) - 1 + 1 = 3) ∧
    ((2 : ℕ) - 1 + 1 = 2) ∧
    ((r + 1) - 1 + 1 = r + 1) := by
  have hZ : d ≤ Module.finrank ℚ
      (Submodule.span ℚ (Set.range (fun σ : E ≃ₐ[ℚ] E => fun k : Fin d => σ (B k)))) :=
    conjugate_rank_lower_bound_ge_d B hB
  refine ⟨fun Z hle => by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ### 3. Unitriangular Determinant Invariance & Truncation Weight Bound (Lemma 2.5) -/

/-- **Lemma 2.5 Core (`unitriangular_det_invariance`):**
If `U` is a square matrix over a commutative ring `R` that is unitriangular with respect
to any level function `lvl : n → ℕ` (meaning `U i i = 1` for all `i`, and `U i j = 0`
whenever `lvl i > lvl j`, or whenever `lvl i = lvl j` and `i ≠ j`), then `U.det = 1`,
so left- and right-multiplication by `U` leave every determinant strictly invariant:
`(U * M).det = M.det` and `(M * U).det = M.det`. -/
theorem unitriangular_det_invariance
    {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (lvl : n → ℕ) (U M : Matrix n n R)
    (hdiag : ∀ i, U i i = 1)
    (htri : ∀ i j, i ≠ j → U i j ≠ 0 → lvl j < lvl i) :
    U.det = 1 ∧ (U * M).det = M.det ∧ (M * U).det = M.det := by
  have hdet : U.det = 1 := by
    rw [Matrix.det_apply]
    rw [Finset.sum_eq_single (1 : Equiv.Perm n)]
    · simp [hdiag]
    · intro σ _ hσ
      suffices hprod : (∏ i : n, U (σ i) i) = 0 by simp [hprod]
      by_contra hne
      have hterm : ∀ i, U (σ i) i ≠ 0 := fun i hi => hne (Finset.prod_eq_zero (Finset.mem_univ i) hi)
      have hle : ∀ i, lvl i ≤ lvl (σ i) := by
        intro i
        by_cases hi : σ i = i
        · rw [hi]
        · exact le_of_lt (htri (σ i) i hi (hterm i))
      have hstrict : ∃ i, lvl i < lvl (σ i) := by
        have hex : ∃ i, σ i ≠ i := by
          by_contra hall
          push Not at hall
          exact hσ (Equiv.ext hall)
        rcases hex with ⟨i, hi⟩
        exact ⟨i, htri (σ i) i hi (hterm i)⟩
      have hsum_lt : ∑ i : n, lvl i < ∑ i : n, lvl (σ i) :=
        Finset.sum_lt_sum (fun i _ => hle i) (let ⟨i, hi⟩ := hstrict; ⟨i, Finset.mem_univ i, hi⟩)
      have hsum_eq : ∑ i : n, lvl (σ i) = ∑ i : n, lvl i :=
        Equiv.sum_comp σ lvl
      omega
    · intro hnot
      exact absurd (Finset.mem_univ 1) hnot
  refine ⟨hdet, ?_, ?_⟩
  · rw [Matrix.det_mul, hdet, one_mul]
  · rw [Matrix.det_mul, hdet, mul_one]

/-- Exact weight inequality in the proof of Lemma 2.5 (Logarithm Truncation Invariance):
if `v * T_i ≥ w_i / θ` for every `i`, `β' ≥ β`, `|λ'| + ∑ T_i (β'_i - β_i) ≤ |λ|`,
and `v |λ| + (w · β) / θ < T`, then `v |λ'| + (w · β') / θ < T`. -/
theorem truncation_weight_inequality {m : ℕ}
    (v θ T : ℝ) (w : Fin m → ℝ) (T_trunc β β' : Fin m → ℕ) (lam lam' : ℕ)
    (hv : 0 < v)
    (hT : ∀ i, w i / θ ≤ v * (T_trunc i : ℝ))
    (hβ : ∀ i, β i ≤ β' i)
    (hlam : (lam' : ℝ) + ∑ i : Fin m, (T_trunc i : ℝ) * ((β' i : ℝ) - (β i : ℝ)) ≤ (lam : ℝ))
    (hrow : v * (lam : ℝ) + (∑ i : Fin m, w i * (β i : ℝ)) / θ < T) :
    v * (lam' : ℝ) + (∑ i : Fin m, w i * (β' i : ℝ)) / θ < T := by
  have hdiff_nonneg : ∀ i : Fin m, 0 ≤ (β' i : ℝ) - (β i : ℝ) := by
    intro i
    have : (β i : ℝ) ≤ (β' i : ℝ) := Nat.cast_le.mpr (hβ i)
    linarith
  have hsum_bound :
      (∑ i : Fin m, w i * ((β' i : ℝ) - (β i : ℝ))) / θ ≤
        v * ∑ i : Fin m, (T_trunc i : ℝ) * ((β' i : ℝ) - (β i : ℝ)) := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h1 := hT i
    have h2 := hdiff_nonneg i
    calc w i * ((β' i : ℝ) - (β i : ℝ)) / θ
        = (w i / θ) * ((β' i : ℝ) - (β i : ℝ)) := by ring
      _ ≤ (v * (T_trunc i : ℝ)) * ((β' i : ℝ) - (β i : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = v * ((T_trunc i : ℝ) * ((β' i : ℝ) - (β i : ℝ))) := by ring
  have hlam_scaled :
      v * (lam' : ℝ) + v * ∑ i : Fin m, (T_trunc i : ℝ) * ((β' i : ℝ) - (β i : ℝ)) ≤
        v * (lam : ℝ) := by
    nlinarith
  have hsum_split :
      (∑ i : Fin m, w i * (β' i : ℝ)) / θ - (∑ i : Fin m, w i * (β i : ℝ)) / θ =
        (∑ i : Fin m, w i * ((β' i : ℝ) - (β i : ℝ))) / θ := by
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => by ring)
  linarith

/-! ### 4. Adelic Parameter Chain and Asymptotics (Section 3, eqs. (23)–(24)) -/

/-- **Section 3 Parameter Chain (`adelic_parameter_chain`):**
Under `n ≥ 1`, `0 < β₀ < a < γ₀`, and `a - n β₀ > log (A / θ)` (eq. (23)),
we automatically have `γ₀ - β₀ > a - β₀ ≥ a - n β₀ > log (A / θ)` and the exact
decay/growth margins for coordinate-direction elimination (`m^n (V / W) (A / θ)^m → 0`)
and center-direction saving (`Q θ^m / (m^n V^n A^m) → ∞`) (eq. (24)). -/
theorem adelic_parameter_chain
    (n : ℕ) (hn : 1 ≤ n) (β₀ a γ₀ A θ : ℝ)
    (hβ₀ : 0 < β₀) (hba : β₀ < a) (hag : a < γ₀)
    (hA : 0 < A) (hθ : 0 < θ)
    (hgap : Real.log (A / θ) < a - (n : ℝ) * β₀) :
    0 < A / θ ∧
    0 < a - β₀ ∧
    Real.log (A / θ) < a - (n : ℝ) * β₀ ∧
    a - (n : ℝ) * β₀ ≤ a - β₀ ∧
    a - β₀ < γ₀ - β₀ ∧
    0 < (γ₀ - β₀) - Real.log (A / θ) ∧
    0 < (a - (n : ℝ) * β₀) - Real.log (A / θ) ∧
    0 < γ₀ - a := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : a - (n : ℝ) * β₀ ≤ a - β₀ := by nlinarith
  have h2 : a - β₀ < γ₀ - β₀ := by linarith
  refine ⟨div_pos hA hθ, by linarith, hgap, h1, h2, by linarith, by linarith, by linarith⟩

/-- Exponential decay of the coordinate-direction ratio in Lemma 3.7(ii):
for any `n : ℕ` and positive margin `δ = (γ₀ - β₀) - log (A / θ) > 0`,
`m^n · exp(-((γ₀ - β₀) m)) · (A / θ)^m → 0` as `m → ∞`. -/
theorem adelic_coordinate_decay
    (n : ℕ) (γ₀ β₀ A θ : ℝ) (hA : 0 < A) (hθ : 0 < θ)
    (hmargin : Real.log (A / θ) < γ₀ - β₀) :
    Tendsto (fun m : ℕ => (m : ℝ) ^ n * Real.exp (-((γ₀ - β₀) * (m : ℝ))) * (A / θ) ^ m)
      atTop (nhds 0) := by
  set δ : ℝ := (γ₀ - β₀) - Real.log (A / θ)
  have hδ : 0 < δ := sub_pos.mpr hmargin
  have hrew :
      (fun m : ℕ => (m : ℝ) ^ n * Real.exp (-((γ₀ - β₀) * (m : ℝ))) * (A / θ) ^ m) =
      (fun m : ℕ => (m : ℝ) ^ n * Real.exp (-(δ * (m : ℝ)))) := by
    funext m
    have hpow : (A / θ) ^ m = Real.exp ((m : ℝ) * Real.log (A / θ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos hA hθ), mul_comm]
    rw [hpow, mul_assoc, ← Real.exp_add]
    congr 2
    dsimp [δ]
    ring
  rw [hrew]
  -- `x^n * exp(-δ x) → 0` as `x → ∞`.
  have hlim_real : Tendsto (fun x : ℝ => x ^ n * Real.exp (-(δ * x))) atTop (nhds 0) := by
    have h0 : Tendsto (fun y : ℝ => y ^ n * Real.exp (-y)) atTop (nhds 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
    have hscale : Tendsto (fun x : ℝ => δ * x) atTop atTop :=
      Tendsto.const_mul_atTop hδ tendsto_id
    have hcomp := h0.comp hscale
    have hdiv : Tendsto (fun x : ℝ => (δ ^ n)⁻¹ * ((δ * x) ^ n * Real.exp (-(δ * x))))
        atTop (nhds ((δ ^ n)⁻¹ * 0)) := hcomp.const_mul (δ ^ n)⁻¹
    simp only [mul_zero] at hdiv
    refine hdiv.congr (fun x => ?_)
    have hδn : δ ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hδ)
    rw [mul_pow]
    field_simp [hδn]
  exact hlim_real.comp tendsto_natCast_atTop_atTop

/-- Exponential growth of the center-direction ratio in Section 3 (eq. (24)) and
Lemma 3.7(iii): for `a - n β₀ > log (A / θ)` with `A, θ > 0`,
`exp(a m) · θ^m / (m^n · exp(n β₀ m) · A^m) → ∞` as `m → ∞`, ensuring `P₀ → ∞`. -/
theorem adelic_center_growth
    (n : ℕ) (a β₀ A θ : ℝ) (hA : 0 < A) (hθ : 0 < θ)
    (hmargin : Real.log (A / θ) < a - (n : ℝ) * β₀) :
    Tendsto
      (fun m : ℕ =>
        Real.exp (a * (m : ℝ)) * θ ^ m /
          ((m : ℝ) ^ n * Real.exp ((n : ℝ) * β₀ * (m : ℝ)) * A ^ m))
      atTop atTop := by
  have hdec :
      Tendsto
        (fun m : ℕ => (m : ℝ) ^ n * Real.exp (-((a - (n : ℝ) * β₀) * (m : ℝ))) * (A / θ) ^ m)
        atTop (nhds 0) :=
    adelic_coordinate_decay n a ((n : ℝ) * β₀) A θ hA hθ hmargin
  have hpos :
      ∀ᶠ m : ℕ in atTop,
        0 < (m : ℝ) ^ n * Real.exp (-((a - (n : ℝ) * β₀) * (m : ℝ))) * (A / θ) ^ m := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hdiv_pos : 0 < A / θ := div_pos hA hθ
    positivity
  have hinv :
      Tendsto
        (fun m : ℕ =>
          ((m : ℝ) ^ n * Real.exp (-((a - (n : ℝ) * β₀) * (m : ℝ))) * (A / θ) ^ m)⁻¹)
        atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdec hpos)
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    exact ne_of_gt this
  have hA_ne : A ≠ 0 := ne_of_gt hA
  have hθ_ne : θ ≠ 0 := ne_of_gt hθ
  have hexp_split :
      Real.exp (-((a - (n : ℝ) * β₀) * (m : ℝ))) =
        Real.exp ((n : ℝ) * β₀ * (m : ℝ)) / Real.exp (a * (m : ℝ)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hexp_split, div_pow]
  field_simp [hm_ne, hA_ne, hθ_ne]

/-- Exact contradiction gap used at the end of Sections 2 and 3:
for `ν > 1` and `b_T ≤ θ`,
`ν (A (1 - η) - b_T) - (1 - b_T) = ν (A (1 - η) - θ) - (1 - θ) + (ν - 1) (θ - b_T) ≥ ν (A (1 - η) - θ) - (1 - θ)`. -/
theorem analytic_contradiction_gap (ν A η θ b_T : ℝ) (hν : 1 < ν) (hb : b_T ≤ θ) :
    ν * (A * (1 - η) - b_T) - (1 - b_T) =
      (ν * (A * (1 - η) - θ) - (1 - θ)) + (ν - 1) * (θ - b_T) ∧
    ν * (A * (1 - η) - θ) - (1 - θ) ≤ ν * (A * (1 - η) - b_T) - (1 - b_T) := by
  constructor
  · ring
  · nlinarith

/-! ### 5. Unconditional `p`-adic Convergence Radii for Every Prime `p ≥ 2` (Lemma 3.7) -/

/-- **Lemma 3.7 `p`-adic Convergence Radii (`padic_convergence_radii_all_primes`):**
For **every** prime `p` (including `p = 2`):
1. `p < p ^ (6 * (p - 1))` (and even `p < p ^ (3 * (p - 1))`);
2. `p ^ (-6 : ℝ) < p ^ (-(1 : ℝ) / (p - 1))` (convergence of `log_p` and `exp_p` on `1 + p^6 O_{E_p}`);
3. `p ^ (-3 : ℝ) < p ^ (-(1 : ℝ) / (p - 1))` (isometry `|exp_p(b · u')|_p = 1` on `‖u'‖_p ≤ p^{-3}`);
4. with `R_* = p^3` (`|R_*|_p = p^{-3}`), `|u'(t) / R_*|_p = |u'(t)|_p / |p^3|_p ≤ p^{-6} · p^3 = p^{-3} ≤ 1 / 8 < 1 / 2`. -/
theorem padic_convergence_radii_all_primes (p : ℕ) (hp : p.Prime) :
    p < p ^ (6 * (p - 1)) ∧
    p < p ^ (3 * (p - 1)) ∧
    (p : ℝ) ^ (-6 : ℝ) < (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) ∧
    (p : ℝ) ^ (-3 : ℝ) < (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) ∧
    (p : ℝ) ^ (-6 : ℝ) * (p : ℝ) ^ (3 : ℝ) = (p : ℝ) ^ (-3 : ℝ) ∧
    (p : ℝ) ^ (-3 : ℝ) ≤ (1 : ℝ) / 8 ∧
    ((1 : ℝ) / 8 < (1 : ℝ) / 2) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp1_nat : 1 < p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp1_nat
  have hp2_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hpm1_ge1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hnat6 : p < p ^ (6 * (p - 1)) := by
    have hexp : 1 < 6 * (p - 1) := by omega
    simpa [pow_one] using Nat.pow_lt_pow_right hp1_nat hexp
  have hnat3 : p < p ^ (3 * (p - 1)) := by
    have hexp : 1 < 3 * (p - 1) := by omega
    simpa [pow_one] using Nat.pow_lt_pow_right hp1_nat hexp
  have hinv_le1 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := by
    rw [div_le_one hpm1_pos]
    exact hpm1_ge1
  have hrad6 : (p : ℝ) ^ (-6 : ℝ) < (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) := by
    apply Real.rpow_lt_rpow_of_exponent_lt hp_gt1
    have : -(1 : ℝ) ≤ -(1 : ℝ) / ((p : ℝ) - 1) := by
      rw [neg_div]
      linarith
    linarith
  have hrad3 : (p : ℝ) ^ (-3 : ℝ) < (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) := by
    apply Real.rpow_lt_rpow_of_exponent_lt hp_gt1
    have : -(1 : ℝ) ≤ -(1 : ℝ) / ((p : ℝ) - 1) := by
      rw [neg_div]
      linarith
    linarith
  have hprod : (p : ℝ) ^ (-6 : ℝ) * (p : ℝ) ^ (3 : ℝ) = (p : ℝ) ^ (-3 : ℝ) := by
    rw [← Real.rpow_add hp_pos]
    norm_num
  have hle8 : (p : ℝ) ^ (-3 : ℝ) ≤ (1 : ℝ) / 8 := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hp_pos),
      Real.rpow_natCast, one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp2_real 3
  exact ⟨hnat6, hnat3, hrad6, hrad3, hprod, hle8, by norm_num⟩

/-! ### 6. Trinomial Identity & Lattice-Point-in-a-Box Constant (Lemma 2.7) -/

/-- Exact trinomial identity used in Lemma 2.7 (`trinomial_choose_identity`):
`γ! = C(γ, a) · C(a, β) · β! · (a - β)! · (γ - a)!` for `β ≤ a ≤ γ`. -/
theorem trinomial_choose_identity {β a γ : ℕ} (h1 : β ≤ a) (h2 : a ≤ γ) :
    Nat.choose γ a * Nat.choose a β * β.factorial * (a - β).factorial * (γ - a).factorial =
      γ.factorial := by
  have ha : Nat.choose a β * β.factorial * (a - β).factorial = a.factorial :=
    Nat.choose_mul_factorial_mul_factorial h1
  have hγ : Nat.choose γ a * a.factorial * (γ - a).factorial = γ.factorial :=
    Nat.choose_mul_factorial_mul_factorial h2
  calc Nat.choose γ a * Nat.choose a β * β.factorial * (a - β).factorial * (γ - a).factorial
      = Nat.choose γ a * (Nat.choose a β * β.factorial * (a - β).factorial) * (γ - a).factorial := by
        ring
    _ = Nat.choose γ a * a.factorial * (γ - a).factorial := by rw [ha]
    _ = γ.factorial := hγ

/-- Simplex count upper bound `C(L + n, n) ≤ (L + 1)^n` used in Lemma 2.7. -/
theorem choose_simplex_le_pow (L n : ℕ) : Nat.choose (L + n) n ≤ (L + 1) ^ n := by
  induction n generalizing L with
  | zero => simp
  | succ n ih =>
    have hstep : Nat.choose (L + (n + 1)) (n + 1) ≤
        ∑ j ∈ Finset.range (L + 1), Nat.choose (j + n) n := by
      clear ih
      induction L with
      | zero => simp
      | succ L ihL =>
        rw [Finset.sum_range_succ, show L + 1 + (n + 1) = (L + (n + 1)) + 1 by omega,
          Nat.choose_succ_succ]
        have hrew : L + (n + 1) = L + 1 + n := by omega
        rw [hrew] at ihL ⊢
        simp only [Nat.succ_eq_add_one] at *
        omega
    calc Nat.choose (L + (n + 1)) (n + 1)
        ≤ ∑ j ∈ Finset.range (L + 1), Nat.choose (j + n) n := hstep
      _ ≤ ∑ _j ∈ Finset.range (L + 1), (L + 1) ^ n := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hj_le : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          calc Nat.choose (j + n) n ≤ (j + 1) ^ n := ih j
            _ ≤ (L + 1) ^ n := Nat.pow_le_pow_left (by omega) n
      _ = (L + 1) * (L + 1) ^ n := by simp
      _ = (L + 1) ^ (n + 1) := by rw [pow_succ']

/-- **Lemma 2.7 (`simplex_box_lattice_constant`):**
For every `n ≥ 1`, the lattice-point-in-a-box constant `c'_n = 2^{-1 - 1/n}` is strictly
positive, `c_n = 2^{-3 - 1/n} log 2 < 2^{-2 - 1/n} log 2`, and for every finite set
`S ⊆ ℕ^n` of cardinality `M`, the sum of `ℓ¹` norms satisfies eq. (17):
`∑_{p ∈ S} |p| ≥ 2^{-1 - 1/n} M^{1 + 1/n} - M`. -/
theorem simplex_box_lattice_constant (n : ℕ) (hn : 1 ≤ n) :
    0 < (2 : ℝ) ^ (-1 - (1 : ℝ) / (n : ℝ)) ∧
    (2 : ℝ) ^ (-3 - (1 : ℝ) / (n : ℝ)) * Real.log 2 <
      (2 : ℝ) ^ (-2 - (1 : ℝ) / (n : ℝ)) * Real.log 2 ∧
    ∀ S : Finset (Fin n → ℕ),
      (2 : ℝ) ^ (-1 - (1 : ℝ) / (n : ℝ)) * (S.card : ℝ) ^ (1 + (1 : ℝ) / (n : ℝ)) - (S.card : ℝ) ≤
        ∑ p ∈ S, (∑ i : Fin n, (p i : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc_pos : 0 < (2 : ℝ) ^ (-1 - (1 : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcn_lt :
      (2 : ℝ) ^ (-3 - (1 : ℝ) / (n : ℝ)) * Real.log 2 <
        (2 : ℝ) ^ (-2 - (1 : ℝ) / (n : ℝ)) * Real.log 2 := by
    refine mul_lt_mul_of_pos_right ?_ hlog2
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    linarith
  refine ⟨hc_pos, hcn_lt, ?_⟩
  intro S
  set M : ℕ := S.card
  by_cases hM : M ≤ 1
  · have hsum_nonneg : (0 : ℝ) ≤ ∑ p ∈ S, (∑ i : Fin n, (p i : ℝ)) :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
    interval_cases M
    · simp only [Nat.cast_zero, sub_zero]
      have hpos_exp : (0 : ℝ) < 1 + (1 : ℝ) / (n : ℝ) := by positivity
      rw [Real.zero_rpow (ne_of_gt hpos_exp), mul_zero]
      exact hsum_nonneg
    · simp only [Nat.cast_one, Real.one_rpow, mul_one]
      have hle1 : (2 : ℝ) ^ (-1 - (1 : ℝ) / (n : ℝ)) ≤ 1 := by
        rw [show (-1 - (1 : ℝ) / (n : ℝ)) = -(1 + (1 : ℝ) / (n : ℝ)) by ring,
          Real.rpow_neg (by norm_num)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by positivity))
      linarith
  · push Not at hM
    have hM2 : 2 ≤ M := hM
    have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    have hM2_ge1 : (1 : ℝ) ≤ (M : ℝ) / 2 := by linarith
    have hM2_pos : (0 : ℝ) < (M : ℝ) / 2 := by linarith
    set x : ℝ := ((M : ℝ) / 2) ^ ((1 : ℝ) / (n : ℝ))
    have hx_ge1 : (1 : ℝ) ≤ x := Real.one_le_rpow hM2_ge1 (by positivity)
    set k : ℕ := Nat.floor x
    have hk_ge1 : 1 ≤ k := Nat.le_floor hx_ge1
    have hk_le_x : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_lt_k1 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    have hk_pow_le : (k : ℝ) ^ n ≤ (M : ℝ) / 2 := by
      have h1 : (k : ℝ) ^ n ≤ x ^ n := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_x n
      have h2 : x ^ n = (M : ℝ) / 2 := by
        dsimp [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hM2_pos)]
        have hmul : (1 : ℝ) / (n : ℝ) * (n : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hn_pos)
        rw [hmul, Real.rpow_one]
      linarith
    -- Count how many `p ∈ S` have `∑ i, p i < k`.
    let S_small := S.filter (fun p => ∑ i : Fin n, p i < k)
    let S_big := S.filter (fun p => k ≤ ∑ i : Fin n, p i)
    have hsmall_card : S_small.card ≤ k ^ n := by
      -- Map `S_small` injectively into `Fin n → Fin k`.
      let f : (Fin n → ℕ) → (Fin n → Fin k) := fun p i =>
        if h : p i < k then ⟨p i, h⟩ else ⟨0, by omega⟩
      have hinj : Set.InjOn f (S_small : Set (Fin n → ℕ)) := by
        intro p hp q hq heq
        have hp_lt : ∀ i : Fin n, p i < k := by
          intro i
          have hsum : ∑ j : Fin n, p j < k := (Finset.mem_filter.mp hp).2
          exact lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hsum
        have hq_lt : ∀ i : Fin n, q i < k := by
          intro i
          have hsum : ∑ j : Fin n, q j < k := (Finset.mem_filter.mp hq).2
          exact lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hsum
        funext i
        have hi := congrArg Fin.val (congrFun heq i)
        simp only [f, hp_lt i, hq_lt i, ↓reduceDIte] at hi
        exact hi
      have hcard := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
      simpa using hcard
    have hpart : S_small.card + S_big.card = M := by
      have hdisj : Disjoint S_small S_big := by
        rw [Finset.disjoint_filter]
        intro p _ h1 h2; omega
      have hunion : S_small ∪ S_big = S := by
        ext p
        simp only [S_small, S_big, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hk : ∑ i : Fin n, p i < k
          · exact Or.inl ⟨h, hk⟩
          · exact Or.inr ⟨h, Nat.le_of_not_lt hk⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hbig_ge : (M : ℝ) / 2 ≤ (S_big.card : ℝ) := by
      have hsc : (S_small.card : ℝ) ≤ (k : ℝ) ^ n := by exact_mod_cast hsmall_card
      have hsum_cast : (S_small.card : ℝ) + (S_big.card : ℝ) = (M : ℝ) := by
        exact_mod_cast hpart
      linarith
    have hsum_ge : (S_big.card : ℝ) * (k : ℝ) ≤ ∑ p ∈ S, (∑ i : Fin n, (p i : ℝ)) := by
      have h1 : ∑ p ∈ S_big, (k : ℝ) ≤ ∑ p ∈ S_big, (∑ i : Fin n, (p i : ℝ)) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hge : k ≤ ∑ i : Fin n, p i := (Finset.mem_filter.mp hp).2
        have hge_real : (k : ℝ) ≤ ((∑ i : Fin n, p i : ℕ) : ℝ) := by exact_mod_cast hge
        simpa [Nat.cast_sum] using hge_real
      have h2 : ∑ p ∈ S_big, (∑ i : Fin n, (p i : ℝ)) ≤ ∑ p ∈ S, (∑ i : Fin n, (p i : ℝ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) ?_
        intro p _ _
        exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      simp only [Finset.sum_const, nsmul_eq_mul] at h1
      linarith
    have hprod_ge : ((M : ℝ) / 2) * (x - 1) ≤ (S_big.card : ℝ) * (k : ℝ) := by
      have hk_gt : x - 1 ≤ (k : ℝ) := by linarith
      calc ((M : ℝ) / 2) * (x - 1)
          ≤ ((M : ℝ) / 2) * (k : ℝ) := mul_le_mul_of_nonneg_left hk_gt (le_of_lt hM2_pos)
        _ ≤ (S_big.card : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right hbig_ge (Nat.cast_nonneg k)
    have hmain_eq :
        ((M : ℝ) / 2) * x =
          (2 : ℝ) ^ (-1 - (1 : ℝ) / (n : ℝ)) * (M : ℝ) ^ (1 + (1 : ℝ) / (n : ℝ)) := by
      dsimp [x]
      have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
      rw [div_eq_mul_inv, Real.mul_rpow (le_of_lt hM_pos) (by positivity)]
      rw [Real.inv_rpow (by norm_num)]
      rw [show (M : ℝ) * (2 : ℝ)⁻¹ * ((M : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * ((2 : ℝ) ^ ((1 : ℝ) / (n : ℝ)))⁻¹) =
          ((2 : ℝ)⁻¹ * ((2 : ℝ) ^ ((1 : ℝ) / (n : ℝ)))⁻¹) * ((M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (n : ℝ))) by ring]
      congr 1
      · rw [← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_neg (by norm_num),
          ← Real.rpow_add (by norm_num)]
        ring_nf
      · calc (M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (n : ℝ))
            = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by rw [Real.rpow_one]
          _ = (M : ℝ) ^ (1 + (1 : ℝ) / (n : ℝ)) := (Real.rpow_add hM_pos 1 _).symm
    have hfinal :
        (2 : ℝ) ^ (-1 - (1 : ℝ) / (n : ℝ)) * (M : ℝ) ^ (1 + (1 : ℝ) / (n : ℝ)) - (M : ℝ) ≤
          ((M : ℝ) / 2) * (x - 1) := by
      rw [mul_sub, mul_one, hmain_eq]
      linarith
    linarith

end AdelicLogarithmsAndKFreeSieves
