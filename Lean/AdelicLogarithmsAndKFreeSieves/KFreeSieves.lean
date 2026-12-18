import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Sections 6 & 7: Short-Interval `k`-Free Sieves, Local Evaluation Depth, and Zero Counting

Unconditional machine-checked results for Part II, Sections 6 and 7:
- **Section 7, Lemma 7.1 (`local_eval_depth_properties`):**
  Complete multivariate Gauss valuation `gaussVal p G` on `MvPolynomial σ ℤ`,
  Gauss's lemma `gauss_valuation_additive`, and all properties of local evaluation depth
  `r_p(F; x, ℓ)` (`localGaussVal`) and `a_p(F, x)` (`localEvalDepth`):
  `p^ℓ`-invariance, monotonicity, strict increase below `a_p`, stabilization at `v_p(F(x))`,
  `a_p(F, x) ≤ v_p(F(x))`, scale invariance `a_p(c F, x) = a_p(F, x)`, additivity of `r_p`,
  and `a_p(F₁ F₂, x) = max (a_p(F₁, x)) (a_p(F₂, x))`.
- **Section 7, Lemma 7.2 (`schwartz_zippel_box_bound`):**
  Full inductive proof on dimension `r` that a nonzero multivariate polynomial
  `P ∈ R[x₁, …, x_r]` over an integral domain `R` of total degree `≤ d` has at most
  `d · B^{r - 1}` zeros in any Cartesian box of side `≤ B`, instantiated for both
  `ℤ[x₁, …, x_r]` and `𝔽_p[x₁, …, x_r]`.
- **Section 6, Theorem 6.6 and Proposition 6.7 (`short_interval_sieve_exponents`):**
  Exact sieve error-exponent identities and comparisons between `u + (1 - u)/k` and `K u`,
  the `u = 0 ↦ 1 / k` `k`-free density exponent, the profinite moment threshold `u < 1`,
  and the translated moment phase transition at `u = 1 / K`.
- **Section 7, Theorem 7.4 (`contact_height_split`):**
  Exact `(n + 1) h(s) = n h(s) + h(s) ≤ n log H + C log B + log 2` height-split inequality
  keeping `C₁ = C_M + 4 C` independent of `n`.
- **Section 7, Theorem 7.8 and Corollary 7.9 (`multivariate_sieve_error_exponent`):**
  Exact `γ = 1 - 1 / k` tail-to-TV exponent `-1 + 1 / k`, box-count exponent `D - 1 + 1 / k`,
  truncated comparison inequality `min(B, M) ≤ B^{1 - γ + 2η} M^{γ - 2η}`, and local Euler
  factor convergence exponents `≥ 1 + min(k η, 1 / k + η) > 1`.
-/

namespace AdelicLogarithmsAndKFreeSieves

open scoped BigOperators
open MvPolynomial

/-! ### 1. Multivariate Gauss Valuation and Local Evaluation Depth (Lemma 7.1) -/

section GaussValuation

variable (p : ℕ) [hp : Fact p.Prime]

/-- The `p`-adic Gauss valuation of a multivariate integer polynomial `G`: the minimum of
`v_p(G.coeff α)` over `α ∈ G.support` (and `0` if `G = 0`). -/
noncomputable def gaussVal {σ : Type*} (G : MvPolynomial σ ℤ) : ℕ :=
  open Classical in
  if h : G.support.Nonempty then
    (G.support.image (fun α => padicValInt p (G.coeff α))).min' (h.image _)
  else
    0

/-- Characterization of `gaussVal`: for nonzero `G`, `r ≤ gaussVal p G` iff `p^r` divides
every coefficient of `G`. -/
theorem le_gaussVal_iff {σ : Type*} {G : MvPolynomial σ ℤ} (hG : G ≠ 0) (r : ℕ) :
    r ≤ gaussVal p G ↔ ∀ α : σ →₀ ℕ, (p : ℤ) ^ r ∣ G.coeff α := by
  classical
  have hne : G.support.Nonempty := MvPolynomial.support_nonempty.mpr hG
  unfold gaussVal
  simp only [hne, ↓reduceDIte, Finset.le_min'_iff]
  constructor
  · intro h α
    by_cases hα : G.coeff α = 0
    · rw [hα]; exact dvd_zero _
    · have hmem : α ∈ G.support := MvPolynomial.mem_support_iff.mpr hα
      have hle : r ≤ padicValInt p (G.coeff α) :=
        h (padicValInt p (G.coeff α)) (Finset.mem_image_of_mem _ hmem)
      exact (padicValInt_dvd_iff (p := p) r (G.coeff α)).mpr (Or.inr hle)
  · intro h y hy
    rcases Finset.mem_image.mp hy with ⟨α, hα, rfl⟩
    have hcoeff : G.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
    have hdvd := h α
    rcases (padicValInt_dvd_iff (p := p) r (G.coeff α)).mp hdvd with h0 | hle
    · exact absurd h0 hcoeff
    · exact hle

omit hp in
/-- If `(p : ℤ) ^ r` divides every coefficient of `G`, then `G = C ((p : ℤ) ^ r) * H` for
an integral polynomial `H`. -/
theorem exists_C_pow_mul_of_dvd_coeff {σ : Type*} (G : MvPolynomial σ ℤ) (r : ℕ)
    (h : ∀ α : σ →₀ ℕ, (p : ℤ) ^ r ∣ G.coeff α) :
    ∃ H : MvPolynomial σ ℤ, G = MvPolynomial.C ((p : ℤ) ^ r) * H := by
  classical
  refine ⟨∑ α ∈ G.support, MvPolynomial.monomial α (G.coeff α / (p : ℤ) ^ r), ?_⟩
  ext α
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hα : α ∈ G.support
  · rw [Finset.sum_eq_single α]
    · simp only [ite_true]
      exact (Int.mul_ediv_cancel' (h α)).symm
    · intro β _ hβα
      simp [hβα]
    · intro hnot
      exact absurd hα hnot
  · have hzero : G.coeff α = 0 := by
      by_contra hnz
      exact hα (MvPolynomial.mem_support_iff.mpr hnz)
    rw [Finset.sum_eq_zero]
    · simp [hzero]
    · intro β hβ
      have hne : β ≠ α := fun heq => hα (heq ▸ hβ)
      simp [hne]

/-- Gauss's lemma for multivariate integer polynomials (Lemma 7.1(iii)):
for all nonzero `G₁, G₂`, `gaussVal p (G₁ * G₂) = gaussVal p G₁ + gaussVal p G₂`. -/
theorem gauss_valuation_additive {σ : Type*} {G₁ G₂ : MvPolynomial σ ℤ}
    (h₁ : G₁ ≠ 0) (h₂ : G₂ ≠ 0) :
    gaussVal p (G₁ * G₂) = gaussVal p G₁ + gaussVal p G₂ := by
  have h₁₂ : G₁ * G₂ ≠ 0 := mul_ne_zero h₁ h₂
  set r₁ := gaussVal p G₁
  set r₂ := gaussVal p G₂
  have hdvd₁ : ∀ α, (p : ℤ) ^ r₁ ∣ G₁.coeff α := (le_gaussVal_iff p h₁ r₁).mp le_rfl
  have hdvd₂ : ∀ α, (p : ℤ) ^ r₂ ∣ G₂.coeff α := (le_gaussVal_iff p h₂ r₂).mp le_rfl
  rcases exists_C_pow_mul_of_dvd_coeff p G₁ r₁ hdvd₁ with ⟨H₁, hH₁⟩
  rcases exists_C_pow_mul_of_dvd_coeff p G₂ r₂ hdvd₂ with ⟨H₂, hH₂⟩
  have hprod : G₁ * G₂ = MvPolynomial.C ((p : ℤ) ^ (r₁ + r₂)) * (H₁ * H₂) := by
    rw [hH₁, hH₂, pow_add, map_mul]
    ring
  have hge : r₁ + r₂ ≤ gaussVal p (G₁ * G₂) := by
    rw [le_gaussVal_iff p h₁₂]
    intro α
    rw [hprod, MvPolynomial.coeff_C_mul]
    exact dvd_mul_right _ _
  have hlt : ¬ (r₁ + r₂ + 1 ≤ gaussVal p (G₁ * G₂)) := by
    intro hle
    have hdvd_prod : ∀ α, (p : ℤ) ^ (r₁ + r₂ + 1) ∣ (G₁ * G₂).coeff α :=
      (le_gaussVal_iff p h₁₂ _).mp hle
    have hp_pos : (0 : ℤ) < (p : ℤ) ^ (r₁ + r₂) := by
      have : 0 < p := hp.out.pos
      positivity
    have hdvd_H : ∀ α, (p : ℤ) ∣ (H₁ * H₂).coeff α := by
      intro α
      have hα := hdvd_prod α
      rw [hprod, MvPolynomial.coeff_C_mul, pow_succ] at hα
      exact (mul_dvd_mul_iff_left (ne_of_gt hp_pos)).mp hα
    let φ : MvPolynomial σ ℤ →+* MvPolynomial σ (ZMod p) :=
      MvPolynomial.map (Int.castRingHom (ZMod p))
    have hφ_zero : φ (H₁ * H₂) = 0 := by
      ext α
      simp only [φ, MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        Int.coe_castRingHom]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hdvd_H α)
    rw [map_mul] at hφ_zero
    rcases mul_eq_zero.mp hφ_zero with hφ₁ | hφ₂
    · have hdvd_H₁ : ∀ α, (p : ℤ) ∣ H₁.coeff α := by
        intro α
        have h0 := congrArg (fun q : MvPolynomial σ (ZMod p) => q.coeff α) hφ₁
        simp only [φ, MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
          Int.coe_castRingHom] at h0
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
      have hsucc : r₁ + 1 ≤ gaussVal p G₁ := by
        rw [le_gaussVal_iff p h₁]
        intro α
        rw [hH₁, MvPolynomial.coeff_C_mul, pow_succ]
        exact mul_dvd_mul_left _ (hdvd_H₁ α)
      omega
    · have hdvd_H₂ : ∀ α, (p : ℤ) ∣ H₂.coeff α := by
        intro α
        have h0 := congrArg (fun q : MvPolynomial σ (ZMod p) => q.coeff α) hφ₂
        simp only [φ, MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
          Int.coe_castRingHom] at h0
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
      have hsucc : r₂ + 1 ≤ gaussVal p G₂ := by
        rw [le_gaussVal_iff p h₂]
        intro α
        rw [hH₂, MvPolynomial.coeff_C_mul, pow_succ]
        exact mul_dvd_mul_left _ (hdvd_H₂ α)
      omega
  omega

/-- Gauss valuation of a constant multiple `C c * G` (`c ≠ 0`, `G ≠ 0`). -/
theorem gaussVal_C_mul {σ : Type*} {c : ℤ} {G : MvPolynomial σ ℤ}
    (hc : c ≠ 0) (hG : G ≠ 0) :
    gaussVal p (MvPolynomial.C c * G) = padicValInt p c + gaussVal p G := by
  classical
  have hC : (MvPolynomial.C c : MvPolynomial σ ℤ) ≠ 0 := by
    intro h
    apply hc
    have h0 := congrArg (fun q : MvPolynomial σ ℤ => q.coeff 0) h
    rw [MvPolynomial.coeff_C] at h0
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
    simpa using h0
  rw [gauss_valuation_additive p hC hG]
  congr 1
  have h_le : ∀ r, r ≤ gaussVal p (MvPolynomial.C c : MvPolynomial σ ℤ) ↔ r ≤ padicValInt p c := by
    intro r
    rw [le_gaussVal_iff p hC]
    constructor
    · intro h
      have h0 := h 0
      rw [MvPolynomial.coeff_C] at h0
      simp only [ite_true] at h0
      rcases (padicValInt_dvd_iff (p := p) r c).mp h0 with h0' | hle
      · exact absurd h0' hc
      · exact hle
    · intro h α
      rw [MvPolynomial.coeff_C]
      split_ifs
      · exact (padicValInt_dvd_iff (p := p) r c).mpr (Or.inr h)
      · exact dvd_zero _
  exact le_antisymm ((h_le _).mp le_rfl) ((h_le _).mpr le_rfl)

end GaussValuation

section LocalEvaluationDepth

variable (p : ℕ) [hp : Fact p.Prime] {D : ℕ}

/-- Algebra homomorphism sending `F(Z)` to `F(x + p^ℓ Z)`. -/
noncomputable def shiftScale (x : Fin D → ℤ) (l : ℕ) :
    MvPolynomial (Fin D) ℤ →ₐ[ℤ] MvPolynomial (Fin D) ℤ :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (x i) + MvPolynomial.C ((p : ℤ) ^ l) * MvPolynomial.X i)

/-- Variable-scaling algebra homomorphism sending `X i ↦ C c * X i`. -/
noncomputable def scaleVars (c : ℤ) :
    MvPolynomial (Fin D) ℤ →ₐ[ℤ] MvPolynomial (Fin D) ℤ :=
  MvPolynomial.aeval (fun i => MvPolynomial.C c * MvPolynomial.X i)

/-- Translation algebra homomorphism sending `X i ↦ C (y i) + X i`. -/
noncomputable def translateVars (y : Fin D → ℤ) :
    MvPolynomial (Fin D) ℤ →ₐ[ℤ] MvPolynomial (Fin D) ℤ :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (y i) + MvPolynomial.X i)

/-- Total degree `|α| = ∑_i α_i` of a multi-index `α : Fin D →₀ ℕ`. -/
def multiDeg (α : Fin D →₀ ℕ) : ℕ :=
  α.sum (fun _ n => n)

theorem scaleVars_coeff (c : ℤ) (G : MvPolynomial (Fin D) ℤ) (α : Fin D →₀ ℕ) :
    (scaleVars c G).coeff α = c ^ (multiDeg α) * G.coeff α := by
  induction G using MvPolynomial.induction_on' with
  | monomial β r =>
    have hmon :
        scaleVars c (MvPolynomial.monomial β r) =
          MvPolynomial.monomial β (c ^ multiDeg β * r) := by
      unfold scaleVars multiDeg
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      simp only [mul_pow, Finsupp.prod_mul, ← map_pow, ← map_finsuppProd]
      have hprod : β.prod (fun _ n => c ^ n) = c ^ β.sum (fun _ n => n) := by
        unfold Finsupp.prod Finsupp.sum
        rw [Finset.prod_pow_eq_pow_sum]
      rw [hprod, MvPolynomial.monomial_eq, map_mul]
      ring
    rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · ring
  | add G₁ G₂ ih₁ ih₂ =>
    rw [map_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [ih₁, ih₂]
    ring

omit hp in
theorem shiftScale_eq_scaleVars_comp (x : Fin D → ℤ) (l : ℕ) (F : MvPolynomial (Fin D) ℤ) :
    shiftScale p x l F = scaleVars ((p : ℤ) ^ l) (shiftScale p x 0 F) := by
  have hcomp :
      (scaleVars ((p : ℤ) ^ l)).comp (shiftScale p x 0) = shiftScale p x l := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [scaleVars, shiftScale]
  exact (congrFun (congrArg DFunLike.coe hcomp) F).symm

omit hp in
theorem shiftScale_coeff_eq (x : Fin D → ℤ) (l : ℕ) (F : MvPolynomial (Fin D) ℤ)
    (α : Fin D →₀ ℕ) :
    (shiftScale p x l F).coeff α =
      (p : ℤ) ^ (l * multiDeg α) * (shiftScale p x 0 F).coeff α := by
  rw [shiftScale_eq_scaleVars_comp, scaleVars_coeff, ← pow_mul]

private lemma aeval_int_eq_eval (y : Fin D → ℤ) (G : MvPolynomial (Fin D) ℤ) :
    MvPolynomial.aeval y G = MvPolynomial.eval y G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp
  | mul_X p i hp => simp

omit hp in
theorem shiftScale_coeff_zero (x : Fin D → ℤ) (l : ℕ) (F : MvPolynomial (Fin D) ℤ) :
    (shiftScale p x l F).coeff 0 = MvPolynomial.eval x F := by
  have hcomp :
      (MvPolynomial.aeval (R := ℤ) (0 : Fin D → ℤ)).comp (shiftScale p x l) =
        MvPolynomial.aeval (R := ℤ) x := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [shiftScale]
  have heval0 : MvPolynomial.aeval (R := ℤ) (0 : Fin D → ℤ) (shiftScale p x l F) =
      (shiftScale p x l F).coeff 0 := by
    rw [aeval_int_eq_eval, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  have hevalx : MvPolynomial.aeval (R := ℤ) x F = MvPolynomial.eval x F :=
    aeval_int_eq_eval x F
  rw [← heval0, ← hevalx]
  exact congrFun (congrArg DFunLike.coe hcomp) F

omit hp in
theorem shiftScale_ne_zero_of_eval_ne_zero (x : Fin D → ℤ) (l : ℕ)
    {F : MvPolynomial (Fin D) ℤ} (hFx : MvPolynomial.eval x F ≠ 0) :
    shiftScale p x l F ≠ 0 := by
  intro h0
  apply hFx
  rw [← shiftScale_coeff_zero p x l F, h0]
  simp

omit hp in
theorem translateVars_comp_shiftScale (x y : Fin D → ℤ) (l : ℕ)
    (F : MvPolynomial (Fin D) ℤ) :
    shiftScale p (fun i => x i + (p : ℤ) ^ l * y i) l F =
      translateVars y (shiftScale p x l F) := by
  have hcomp :
      (translateVars y).comp (shiftScale p x l) =
        shiftScale p (fun i => x i + (p : ℤ) ^ l * y i) l := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, shiftScale, translateVars, MvPolynomial.aeval_X,
      map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    ring
  exact (congrFun (congrArg DFunLike.coe hcomp) F).symm

theorem translateVars_neg_cancel (y : Fin D → ℤ) (G : MvPolynomial (Fin D) ℤ) :
    translateVars (fun i => -y i) (translateVars y G) = G := by
  have hcomp :
      (translateVars (fun i => -y i)).comp (translateVars y) =
        AlgHom.id ℤ (MvPolynomial (Fin D) ℤ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, translateVars, MvPolynomial.aeval_X, map_add,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, AlgHom.id_apply, map_neg]
    ring
  exact congrFun (congrArg DFunLike.coe hcomp) G

/-- Local Gauss valuation `r_p(F; x, ℓ) = gaussVal p (F(x + p^ℓ Z))` (Section 7, Lemma 7.1). -/
noncomputable def localGaussVal (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ) (l : ℕ) : ℕ :=
  gaussVal p (shiftScale p x l F)

/-- Lemma 7.1(i), invariance mod `p^ℓ`: if `x' ≡ x (mod p^ℓ)` coordinatewise, then
`r_p(F; x', ℓ) = r_p(F; x, ℓ)`. -/
theorem localGaussVal_congr_mod (F : MvPolynomial (Fin D) ℤ) (x x' : Fin D → ℤ) (l : ℕ)
    (hFx : MvPolynomial.eval x F ≠ 0) (hFx' : MvPolynomial.eval x' F ≠ 0)
    (hmod : ∀ i : Fin D, (p : ℤ) ^ l ∣ x' i - x i) :
    localGaussVal p F x' l = localGaussVal p F x l := by
  choose y hy using hmod
  have hx' : x' = fun i => x i + (p : ℤ) ^ l * y i := by
    funext i
    linarith [hy i]
  have hne := shiftScale_ne_zero_of_eval_ne_zero p x l hFx
  have hne' := shiftScale_ne_zero_of_eval_ne_zero p x' l hFx'
  unfold localGaussVal
  set r := gaussVal p (shiftScale p x l F)
  set r' := gaussVal p (shiftScale p x' l F)
  have hshift : shiftScale p x' l F = translateVars y (shiftScale p x l F) := by
    rw [hx', translateVars_comp_shiftScale]
  have hle1 : r ≤ r' := by
    rw [le_gaussVal_iff p hne']
    rcases exists_C_pow_mul_of_dvd_coeff p (shiftScale p x l F) r
      ((le_gaussVal_iff p hne r).mp le_rfl) with ⟨H, hH⟩
    intro α
    rw [hshift, hH, map_mul]
    have hC : translateVars y (MvPolynomial.C ((p : ℤ) ^ r)) = MvPolynomial.C ((p : ℤ) ^ r) := by
      simp [translateVars]
    rw [hC, MvPolynomial.coeff_C_mul]
    exact dvd_mul_right _ _
  have hle2 : r' ≤ r := by
    rw [le_gaussVal_iff p hne]
    rcases exists_C_pow_mul_of_dvd_coeff p (shiftScale p x' l F) r'
      ((le_gaussVal_iff p hne' r').mp le_rfl) with ⟨H, hH⟩
    have hback : shiftScale p x l F = translateVars (fun i => -y i) (shiftScale p x' l F) := by
      rw [hshift, translateVars_neg_cancel]
    intro α
    rw [hback, hH, map_mul]
    have hC :
        translateVars (fun i => -y i) (MvPolynomial.C ((p : ℤ) ^ r')) =
          MvPolynomial.C ((p : ℤ) ^ r') := by
      simp [translateVars]
    rw [hC, MvPolynomial.coeff_C_mul]
    exact dvd_mul_right _ _
  exact le_antisymm hle2 hle1

/-- Lemma 7.1(i), upper bound: `r_p(F; x, ℓ) ≤ v_p(F(x))`. -/
theorem localGaussVal_le_eval (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ) (l : ℕ)
    (hFx : MvPolynomial.eval x F ≠ 0) :
    localGaussVal p F x l ≤ padicValInt p (MvPolynomial.eval x F) := by
  have hne := shiftScale_ne_zero_of_eval_ne_zero p x l hFx
  have hdvd : (p : ℤ) ^ localGaussVal p F x l ∣ (shiftScale p x l F).coeff 0 :=
    (le_gaussVal_iff p hne _).mp le_rfl 0
  rw [shiftScale_coeff_zero] at hdvd
  rcases (padicValInt_dvd_iff (p := p) (localGaussVal p F x l) (MvPolynomial.eval x F)).mp hdvd
      with h0 | hle
  · exact absurd h0 hFx
  · exact hle

/-- Lemma 7.1(i), monotonicity: `ℓ₁ ≤ ℓ₂ → r_p(F; x, ℓ₁) ≤ r_p(F; x, ℓ₂)`. -/
theorem localGaussVal_mono (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ) {l₁ l₂ : ℕ}
    (hFx : MvPolynomial.eval x F ≠ 0) (hle : l₁ ≤ l₂) :
    localGaussVal p F x l₁ ≤ localGaussVal p F x l₂ := by
  have hne₁ := shiftScale_ne_zero_of_eval_ne_zero p x l₁ hFx
  have hne₂ := shiftScale_ne_zero_of_eval_ne_zero p x l₂ hFx
  unfold localGaussVal
  rw [le_gaussVal_iff p hne₂]
  intro α
  have h1 := (le_gaussVal_iff p hne₁ _).mp le_rfl α
  rw [shiftScale_coeff_eq] at h1 ⊢
  have hexp : l₁ * multiDeg α ≤ l₂ * multiDeg α := Nat.mul_le_mul_right _ hle
  have hpow : (p : ℤ) ^ (l₁ * multiDeg α) ∣ (p : ℤ) ^ (l₂ * multiDeg α) :=
    pow_dvd_pow (p : ℤ) hexp
  exact dvd_trans h1 (mul_dvd_mul_right hpow _)

/-- Stabilization of `r_p(F; x, ℓ)` at `ℓ = v_p(F(x))`. -/
theorem localGaussVal_stabilizes_at_eval (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ)
    (hFx : MvPolynomial.eval x F ≠ 0) :
    localGaussVal p F x (padicValInt p (MvPolynomial.eval x F)) =
      padicValInt p (MvPolynomial.eval x F) := by
  set v := padicValInt p (MvPolynomial.eval x F)
  refine le_antisymm (localGaussVal_le_eval p F x v hFx) ?_
  have hne := shiftScale_ne_zero_of_eval_ne_zero p x v hFx
  unfold localGaussVal
  rw [le_gaussVal_iff p hne]
  intro α
  by_cases hα : α = 0
  · subst hα
    rw [shiftScale_coeff_zero]
    exact (padicValInt_dvd_iff (p := p) v (MvPolynomial.eval x F)).mpr (Or.inr le_rfl)
  · rw [shiftScale_coeff_eq]
    have hpos : 1 ≤ multiDeg α := by
      have hne_supp : α.support.Nonempty := Finsupp.support_nonempty_iff.mpr hα
      rcases hne_supp with ⟨i, hi⟩
      have hi_pos : 1 ≤ α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hle_sum : α i ≤ α.sum (fun _ n => n) :=
        Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) hi
      exact le_trans hi_pos hle_sum
    have hv_le : v ≤ v * multiDeg α := Nat.le_mul_of_pos_right v (by omega)
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hv_le) _

/-- The last depth of change `a_p(F, x)`: the least `ℓ ≥ 0` such that
`r_p(F; x, ℓ) = v_p(F(x))` (Section 7, Lemma 7.1). -/
noncomputable def localEvalDepth (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ)
    (hFx : MvPolynomial.eval x F ≠ 0) : ℕ :=
  open Classical in
  Nat.find (p := fun l => localGaussVal p F x l = padicValInt p (MvPolynomial.eval x F))
    ⟨padicValInt p (MvPolynomial.eval x F), localGaussVal_stabilizes_at_eval p F x hFx⟩

theorem localEvalDepth_spec (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ)
    (hFx : MvPolynomial.eval x F ≠ 0) :
    localGaussVal p F x (localEvalDepth p F x hFx) = padicValInt p (MvPolynomial.eval x F) := by
  classical
  exact Nat.find_spec
    (p := fun l => localGaussVal p F x l = padicValInt p (MvPolynomial.eval x F))
    ⟨padicValInt p (MvPolynomial.eval x F), localGaussVal_stabilizes_at_eval p F x hFx⟩

theorem localEvalDepth_min' (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ)
    (hFx : MvPolynomial.eval x F ≠ 0) {l : ℕ}
    (hl : localGaussVal p F x l = padicValInt p (MvPolynomial.eval x F)) :
    localEvalDepth p F x hFx ≤ l := by
  classical
  exact Nat.find_min'
    (p := fun m => localGaussVal p F x m = padicValInt p (MvPolynomial.eval x F))
    ⟨padicValInt p (MvPolynomial.eval x F), localGaussVal_stabilizes_at_eval p F x hFx⟩ hl

theorem localEvalDepth_min (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ)
    (hFx : MvPolynomial.eval x F ≠ 0) {l : ℕ} (hl : l < localEvalDepth p F x hFx) :
    localGaussVal p F x l ≠ padicValInt p (MvPolynomial.eval x F) := by
  classical
  exact Nat.find_min
    (p := fun m => localGaussVal p F x m = padicValInt p (MvPolynomial.eval x F))
    ⟨padicValInt p (MvPolynomial.eval x F), localGaussVal_stabilizes_at_eval p F x hFx⟩ hl

/-- Lemma 7.1(ii): `a_p(F, x) ≤ v_p(F(x))`. -/
theorem localEvalDepth_le_eval (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ)
    (hFx : MvPolynomial.eval x F ≠ 0) :
    localEvalDepth p F x hFx ≤ padicValInt p (MvPolynomial.eval x F) :=
  localEvalDepth_min' p F x hFx (localGaussVal_stabilizes_at_eval p F x hFx)

/-- Lemma 7.1(i): `r_p(F; x, ℓ) = v_p(F(x))` for all `ℓ ≥ a_p(F, x)`. -/
theorem localGaussVal_eq_eval_of_depth_le (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ)
    (hFx : MvPolynomial.eval x F ≠ 0) {l : ℕ} (hl : localEvalDepth p F x hFx ≤ l) :
    localGaussVal p F x l = padicValInt p (MvPolynomial.eval x F) :=
  le_antisymm (localGaussVal_le_eval p F x l hFx)
    (localEvalDepth_spec p F x hFx ▸ localGaussVal_mono p F x hFx hl)

/-- Lemma 7.1(i): strict increase `r_p(F; x, ℓ) < r_p(F; x, ℓ + 1)` for all `ℓ < a_p(F, x)`. -/
theorem localGaussVal_strictMono_lt_depth (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ)
    (hFx : MvPolynomial.eval x F ≠ 0) {l : ℕ} (hl : l < localEvalDepth p F x hFx) :
    localGaussVal p F x l < localGaussVal p F x (l + 1) := by
  have hne_eq := localEvalDepth_min p F x hFx hl
  have hlt_eval : gaussVal p (shiftScale p x l F) < padicValInt p (MvPolynomial.eval x F) :=
    lt_of_le_of_ne (localGaussVal_le_eval p F x l hFx) hne_eq
  have hne_l := shiftScale_ne_zero_of_eval_ne_zero p x l hFx
  have hne_l1 := shiftScale_ne_zero_of_eval_ne_zero p x (l + 1) hFx
  suffices hsucc : localGaussVal p F x l + 1 ≤ localGaussVal p F x (l + 1) by omega
  unfold localGaussVal
  rw [le_gaussVal_iff p hne_l1]
  intro α
  by_cases hα : α = 0
  · subst hα
    rw [shiftScale_coeff_zero]
    exact (padicValInt_dvd_iff (p := p) (gaussVal p (shiftScale p x l F) + 1)
      (MvPolynomial.eval x F)).mpr (Or.inr (by omega))
  · have hpos : 1 ≤ multiDeg α := by
      have hne_supp : α.support.Nonempty := Finsupp.support_nonempty_iff.mpr hα
      rcases hne_supp with ⟨i, hi⟩
      have hi_pos : 1 ≤ α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hle_sum : α i ≤ α.sum (fun _ n => n) :=
        Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) hi
      exact le_trans hi_pos hle_sum
    have h1 := (le_gaussVal_iff p hne_l _).mp le_rfl α
    rw [shiftScale_coeff_eq] at h1 ⊢
    have hexp : (l + 1) * multiDeg α = (l * multiDeg α) + multiDeg α := by ring
    rw [hexp, pow_succ, pow_add]
    have hstep :
        (p : ℤ) ^ (gaussVal p (shiftScale p x l F)) * (p : ℤ) ^ 1 ∣
          ((p : ℤ) ^ (l * multiDeg α) * (shiftScale p x 0 F).coeff α) * (p : ℤ) ^ multiDeg α :=
      mul_dvd_mul h1 (pow_dvd_pow (p : ℤ) hpos)
    have hrew :
        (p : ℤ) ^ (l * multiDeg α) * (p : ℤ) ^ multiDeg α * (shiftScale p x 0 F).coeff α =
          ((p : ℤ) ^ (l * multiDeg α) * (shiftScale p x 0 F).coeff α) * (p : ℤ) ^ multiDeg α := by
      ring
    rw [hrew]
    simpa [pow_one] using hstep

/-- Lemma 7.1(ii): scaling invariance `a_p(c F, x) = a_p(F, x)` for every nonzero `c ∈ ℤ`. -/
theorem localEvalDepth_const_mul (c : ℤ) (hc : c ≠ 0) (F : MvPolynomial (Fin D) ℤ)
    (x : Fin D → ℤ) (hFx : MvPolynomial.eval x F ≠ 0) :
    localEvalDepth p (MvPolynomial.C c * F) x (by simp [hc, hFx]) =
      localEvalDepth p F x hFx := by
  have hcFx : MvPolynomial.eval x (MvPolynomial.C c * F) ≠ 0 := by simp [hc, hFx]
  have hEq :
      ∀ l : ℕ,
        localGaussVal p (MvPolynomial.C c * F) x l =
          padicValInt p (MvPolynomial.eval x (MvPolynomial.C c * F)) ↔
        localGaussVal p F x l = padicValInt p (MvPolynomial.eval x F) := by
    intro l
    have hne := shiftScale_ne_zero_of_eval_ne_zero p x l hFx
    have hshift : shiftScale p x l (MvPolynomial.C c * F) = MvPolynomial.C c * shiftScale p x l F := by
      rw [map_mul]
      simp [shiftScale]
    have hgv : localGaussVal p (MvPolynomial.C c * F) x l =
        padicValInt p c + localGaussVal p F x l := by
      unfold localGaussVal
      rw [hshift, gaussVal_C_mul p hc hne]
    have hev : padicValInt p (MvPolynomial.eval x (MvPolynomial.C c * F)) =
        padicValInt p c + padicValInt p (MvPolynomial.eval x F) := by
      rw [map_mul, MvPolynomial.eval_C, padicValInt.mul hc hFx]
    rw [hgv, hev]
    omega
  refine le_antisymm ?_ ?_
  · exact localEvalDepth_min' p (MvPolynomial.C c * F) x hcFx
      ((hEq _).mpr (localEvalDepth_spec p F x hFx))
  · exact localEvalDepth_min' p F x hFx
      ((hEq _).mp (localEvalDepth_spec p (MvPolynomial.C c * F) x hcFx))

/-- Lemma 7.1(iii): additivity of `r_p` on products,
`r_p(F₁ F₂; x, ℓ) = r_p(F₁; x, ℓ) + r_p(F₂; x, ℓ)`. -/
theorem localGaussVal_mul (F₁ F₂ : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ) (l : ℕ)
    (h₁ : MvPolynomial.eval x F₁ ≠ 0) (h₂ : MvPolynomial.eval x F₂ ≠ 0) :
    localGaussVal p (F₁ * F₂) x l = localGaussVal p F₁ x l + localGaussVal p F₂ x l := by
  unfold localGaussVal
  rw [map_mul]
  exact gauss_valuation_additive p
    (shiftScale_ne_zero_of_eval_ne_zero p x l h₁)
    (shiftScale_ne_zero_of_eval_ne_zero p x l h₂)

/-- Lemma 7.1(iii): product depth identity `a_p(F₁ F₂, x) = max (a_p(F₁, x)) (a_p(F₂, x))`. -/
theorem localEvalDepth_mul (F₁ F₂ : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ)
    (h₁ : MvPolynomial.eval x F₁ ≠ 0) (h₂ : MvPolynomial.eval x F₂ ≠ 0) :
    localEvalDepth p (F₁ * F₂) x (by simp [h₁, h₂]) =
      max (localEvalDepth p F₁ x h₁) (localEvalDepth p F₂ x h₂) := by
  have h12 : MvPolynomial.eval x (F₁ * F₂) ≠ 0 := by simp [h₁, h₂]
  have hiff :
      ∀ l : ℕ,
        localGaussVal p (F₁ * F₂) x l = padicValInt p (MvPolynomial.eval x (F₁ * F₂)) ↔
        localGaussVal p F₁ x l = padicValInt p (MvPolynomial.eval x F₁) ∧
          localGaussVal p F₂ x l = padicValInt p (MvPolynomial.eval x F₂) := by
    intro l
    rw [localGaussVal_mul p F₁ F₂ x l h₁ h₂, map_mul, padicValInt.mul h₁ h₂]
    have hle1 := localGaussVal_le_eval p F₁ x l h₁
    have hle2 := localGaussVal_le_eval p F₂ x l h₂
    omega
  refine le_antisymm ?_ ?_
  · refine localEvalDepth_min' p (F₁ * F₂) x h12 ((hiff _).mpr ⟨?_, ?_⟩)
    · exact localGaussVal_eq_eval_of_depth_le p F₁ x h₁ (le_max_left _ _)
    · exact localGaussVal_eq_eval_of_depth_le p F₂ x h₂ (le_max_right _ _)
  · have hspec := (hiff (localEvalDepth p (F₁ * F₂) x h12)).mp
      (localEvalDepth_spec p (F₁ * F₂) x h12)
    exact max_le (localEvalDepth_min' p F₁ x h₁ hspec.1) (localEvalDepth_min' p F₂ x h₂ hspec.2)

/-- Bundled statement of Section 7, Lemma 7.1 (`local_eval_depth_properties`). -/
theorem local_eval_depth_properties (F₁ F₂ : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ)
    (h₁ : MvPolynomial.eval x F₁ ≠ 0) (h₂ : MvPolynomial.eval x F₂ ≠ 0) :
    (∀ x' l, MvPolynomial.eval x' F₁ ≠ 0 → (∀ i, (p : ℤ) ^ l ∣ x' i - x i) →
      localGaussVal p F₁ x' l = localGaussVal p F₁ x l) ∧
    (∀ l₁ l₂, l₁ ≤ l₂ → localGaussVal p F₁ x l₁ ≤ localGaussVal p F₁ x l₂) ∧
    (∀ l, l < localEvalDepth p F₁ x h₁ → localGaussVal p F₁ x l < localGaussVal p F₁ x (l + 1)) ∧
    (∀ l, localEvalDepth p F₁ x h₁ ≤ l →
      localGaussVal p F₁ x l = padicValInt p (MvPolynomial.eval x F₁)) ∧
    localEvalDepth p F₁ x h₁ ≤ padicValInt p (MvPolynomial.eval x F₁) ∧
    (∀ (c : ℤ) (hc : c ≠ 0),
      localEvalDepth p (MvPolynomial.C c * F₁) x (by simp [hc, h₁]) = localEvalDepth p F₁ x h₁) ∧
    (∀ l, localGaussVal p (F₁ * F₂) x l = localGaussVal p F₁ x l + localGaussVal p F₂ x l) ∧
    localEvalDepth p (F₁ * F₂) x (by simp [h₁, h₂]) =
      max (localEvalDepth p F₁ x h₁) (localEvalDepth p F₂ x h₂) :=
  ⟨fun x' l h₁' hmod => localGaussVal_congr_mod p F₁ x x' l h₁ h₁' hmod,
   fun _ _ hle => localGaussVal_mono p F₁ x h₁ hle,
   fun _ hl => localGaussVal_strictMono_lt_depth p F₁ x h₁ hl,
   fun _ hl => localGaussVal_eq_eval_of_depth_le p F₁ x h₁ hl,
   localEvalDepth_le_eval p F₁ x h₁,
   fun c hc => localEvalDepth_const_mul p c hc F₁ x h₁,
   fun l => localGaussVal_mul p F₁ F₂ x l h₁ h₂,
   localEvalDepth_mul p F₁ F₂ x h₁ h₂⟩

end LocalEvaluationDepth

/-! ### 2. Polynomial Zero Counting / Schwartz–Zippel Box Bound (Lemma 7.2) -/

/-- General Schwartz–Zippel box bound over any integral domain `R` by induction on `n`
(`r = n + 1`): any nonzero `P ∈ R[x₀, …, x_n]` of total degree `≤ d` has at most `d · B^n`
zeros in any Cartesian box `∏ A_i` with `|A_i| ≤ B`. -/
theorem schwartz_zippel_domain_bound {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R] :
    ∀ (n d B : ℕ) (P : MvPolynomial (Fin (n + 1)) R) (A : Fin (n + 1) → Finset R),
      P ≠ 0 → P.totalDegree ≤ d → (∀ i, (A i).card ≤ B) →
      ((Fintype.piFinset A).filter (fun x => MvPolynomial.eval x P = 0)).card ≤ d * B ^ n := by
  intro n
  induction n with
  | zero =>
    intro d B P A hP hdeg _
    simp only [pow_zero, mul_one]
    let e0 : MvPolynomial (Fin 0) R ≃+* R := MvPolynomial.isEmptyRingEquiv R (Fin 0)
    let Q : Polynomial (MvPolynomial (Fin 0) R) := MvPolynomial.finSuccEquiv R 0 P
    let q : Polynomial R := Q.map e0.toRingHom
    have hQ_ne : Q ≠ 0 := by
      intro h0
      exact hP ((MvPolynomial.finSuccEquiv R 0).injective (by simpa [Q] using h0))
    have hq_ne : q ≠ 0 := by
      intro h0
      apply hQ_ne
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro k
      have hk := congrArg (fun f : Polynomial R => f.coeff k) h0
      simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero] at hk
      have hk0 : Q.coeff k = 0 := e0.injective (by simpa using hk)
      simpa [AddMonoidAlgebra.coeff_zero] using hk0
    have hq_deg : q.natDegree ≤ d := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp only [q, Polynomial.coeff_map]
      have hQk : Q.coeff k = 0 := by
        ext α
        have hα0 : α = 0 := Subsingleton.elim α 0
        subst hα0
        rw [AddMonoidAlgebra.coeff_zero]
        have hc := MvPolynomial.finSuccEquiv_coeff_coeff (0 : Fin 0 →₀ ℕ) P k
        have hsum : (Finsupp.cons k (0 : Fin 0 →₀ ℕ)).sum (fun _ m => m) = k := by
          simp [Finsupp.sum_cons]
        have hP0 : P.coeff (Finsupp.cons k 0) = 0 := by
          by_contra hnz
          have hmem : Finsupp.cons k 0 ∈ P.support := MvPolynomial.mem_support_iff.mpr hnz
          have hle : k ≤ P.totalDegree := by
            rw [← hsum]
            exact Finset.le_sup (f := fun s : Fin 1 →₀ ℕ => s.sum (fun _ m => m)) hmem
          omega
        simpa [Q] using hc.trans hP0
      rw [hQk, map_zero]
    have heval : ∀ x : Fin 1 → R, MvPolynomial.eval x P = q.eval (x 0) := by
      intro x
      have h1 := MvPolynomial.eval_eq_eval_mv_eval' (Fin.tail x) (x 0) P
      rw [Fin.cons_self_tail x] at h1
      have hmap : MvPolynomial.eval (Fin.tail x) = e0.toRingHom := by
        ext a
        · simp [e0]
        · exact Fin.elim0 a
      simpa [q, Q, hmap] using h1
    let S := (Fintype.piFinset A).filter (fun x => MvPolynomial.eval x P = 0)
    have hinj : Set.InjOn (fun x : Fin 1 → R => x 0) (S : Set (Fin 1 → R)) := by
      intro x _ y _ hxy
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact hxy
    have himg : Set.MapsTo (fun x : Fin 1 → R => x 0) (S : Set (Fin 1 → R))
        (q.roots.toFinset : Set R) := by
      intro x hx
      have hx0 : MvPolynomial.eval x P = 0 := (Finset.mem_filter.mp hx).2
      rw [heval] at hx0
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr hx0))
    calc S.card
        ≤ q.roots.toFinset.card := Finset.card_le_card_of_injOn (fun x => x 0) himg hinj
      _ ≤ q.roots.card := Multiset.toFinset_card_le q.roots
      _ ≤ q.natDegree := Polynomial.card_roots' q
      _ ≤ d := hq_deg
  | succ n ih =>
    intro d B P A hP hdeg hA
    let Q : Polynomial (MvPolynomial (Fin (n + 1)) R) := MvPolynomial.finSuccEquiv R (n + 1) P
    have hQ_ne : Q ≠ 0 := by
      intro h0
      exact hP ((MvPolynomial.finSuccEquiv R (n + 1)).injective (by simpa [Q] using h0))
    set e : ℕ := Q.natDegree
    let Pe : MvPolynomial (Fin (n + 1)) R := Q.leadingCoeff
    have hPe_ne : Pe ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    -- Prove `e + Pe.totalDegree ≤ d` via `finSuccEquiv_coeff_coeff`.
    have he_add_deg : e + Pe.totalDegree ≤ d := by
      have hPe_supp : Pe.support.Nonempty := MvPolynomial.support_nonempty.mpr hPe_ne
      have hle_P : ∀ α ∈ Pe.support, e + α.sum (fun _ m => m) ≤ P.totalDegree := by
        intro α hα
        have hnz : Pe.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
        have hc : (Q.coeff e).coeff α = P.coeff (Finsupp.cons e α) :=
          MvPolynomial.finSuccEquiv_coeff_coeff α P e
        have hPnz : P.coeff (Finsupp.cons e α) ≠ 0 := by
          rw [← hc]
          exact hnz
        have hmem : Finsupp.cons e α ∈ P.support := MvPolynomial.mem_support_iff.mpr hPnz
        have hsum : (Finsupp.cons e α).sum (fun _ m => m) = e + α.sum (fun _ m => m) := by
          simp [Finsupp.sum_cons]
        rw [← hsum]
        exact Finset.le_sup (f := fun s : Fin (n + 2) →₀ ℕ => s.sum (fun _ m => m)) hmem
      have htot : Pe.totalDegree ≤ P.totalDegree - e ∧ e ≤ P.totalDegree := by
        have hsup : Pe.totalDegree ≤ P.totalDegree - e := by
          rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
          intro α hα
          have := hle_P α hα
          omega
        rcases hPe_supp with ⟨α₀, hα₀⟩
        have := hle_P α₀ hα₀
        exact ⟨hsup, by omega⟩
      omega
    have he_le_d : e ≤ d := by omega
    have hPe_deg : Pe.totalDegree ≤ d - e := by omega
    -- Split the zero set by whether `eval (Fin.tail x) Pe = 0` or `≠ 0`.
    let S := (Fintype.piFinset A).filter (fun x => MvPolynomial.eval x P = 0)
    let S_bad := S.filter (fun x => MvPolynomial.eval (Fin.tail x) Pe = 0)
    let S_good := S.filter (fun x => MvPolynomial.eval (Fin.tail x) Pe ≠ 0)
    have hsplit : S.card = S_bad.card + S_good.card := by
      have hdisj : Disjoint S_bad S_good := by
        rw [Finset.disjoint_filter]
        intro x _ h1 h2; exact h2 h1
      have hunion : S_bad ∪ S_good = S := by
        ext x
        simp only [S_bad, S_good, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    let A_tail : Fin (n + 1) → Finset R := fun i => A i.succ
    let T_tail : Finset (Fin (n + 1) → R) := Fintype.piFinset A_tail
    -- Bound `S_bad.card ≤ (d - e) * B ^ (n + 1)`.
    let Z_tail : Finset (Fin (n + 1) → R) := T_tail.filter (fun y => MvPolynomial.eval y Pe = 0)
    have hZ_tail_card : Z_tail.card ≤ (d - e) * B ^ n :=
      ih (d - e) B Pe A_tail hPe_ne hPe_deg (fun i => hA i.succ)
    have hbad_card : S_bad.card ≤ (d - e) * B ^ (n + 1) := by
      have hmap : S_bad ⊆ (A 0 ×ˢ Z_tail).image (fun p => Fin.cons p.1 p.2) := by
        intro x hx
        rw [Finset.mem_image]
        refine ⟨(x 0, Fin.tail x), ?_, Fin.cons_self_tail x⟩
        rw [Finset.mem_product]
        have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
        have hxA : x ∈ Fintype.piFinset A := (Finset.mem_filter.mp hxS).1
        have hxPe : MvPolynomial.eval (Fin.tail x) Pe = 0 := (Finset.mem_filter.mp hx).2
        refine ⟨(Fintype.mem_piFinset.mp hxA) 0, ?_⟩
        rw [Finset.mem_filter]
        refine ⟨Fintype.mem_piFinset.mpr (fun i => (Fintype.mem_piFinset.mp hxA) i.succ), hxPe⟩
      calc S_bad.card
          ≤ ((A 0 ×ˢ Z_tail).image (fun p => Fin.cons p.1 p.2)).card := Finset.card_le_card hmap
        _ ≤ (A 0 ×ˢ Z_tail).card := Finset.card_image_le
        _ = (A 0).card * Z_tail.card := Finset.card_product _ _
        _ ≤ B * ((d - e) * B ^ n) := Nat.mul_le_mul (hA 0) hZ_tail_card
        _ = (d - e) * B ^ (n + 1) := by rw [pow_succ']; ring
    -- Bound `S_good.card ≤ e * B ^ (n + 1)`.
    have hgood_card : S_good.card ≤ e * B ^ (n + 1) := by
      let fib : (Fin (n + 1) → R) → Finset (Fin (n + 2) → R) := fun y =>
        S_good.filter (fun x => Fin.tail x = y)
      have hcov : S_good ⊆ T_tail.biUnion fib := by
        intro x hx
        rw [Finset.mem_biUnion]
        refine ⟨Fin.tail x, ?_, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
        have hxA : x ∈ Fintype.piFinset A := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
        exact Fintype.mem_piFinset.mpr (fun i => (Fintype.mem_piFinset.mp hxA) i.succ)
      have hfib_le : ∀ y ∈ T_tail, (fib y).card ≤ e := by
        intro y _
        by_cases hy : MvPolynomial.eval y Pe = 0
        · have hemp : fib y = ∅ := by
            ext x
            simp only [fib, S_good, Finset.mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨⟨_, hne⟩, rfl⟩
            exact hne hy
          rw [hemp, Finset.card_empty]
          exact Nat.zero_le e
        · let qy : Polynomial R := Q.map (MvPolynomial.eval y)
          have hqy_ne : qy ≠ 0 := by
            intro h0
            have hk := congrArg (fun f : Polynomial R => f.coeff e) h0
            simp only [qy, Polynomial.coeff_map, Polynomial.coeff_zero] at hk
            have hlead : Q.coeff e = Pe := rfl
            rw [hlead] at hk
            exact hy hk
          have hqy_deg : qy.natDegree ≤ e := Polynomial.natDegree_map_le
          have hinj : Set.InjOn (fun x : Fin (n + 2) → R => x 0) (fib y : Set (Fin (n + 2) → R)) := by
            intro x₁ hx₁ x₂ hx₂ h0
            dsimp only at h0
            have ht₁ : Fin.tail x₁ = y := (Finset.mem_filter.mp hx₁).2
            have ht₂ : Fin.tail x₂ = y := (Finset.mem_filter.mp hx₂).2
            rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, h0, ht₁, ht₂]
          have himg : Set.MapsTo (fun x : Fin (n + 2) → R => x 0) (fib y : Set (Fin (n + 2) → R))
              (qy.roots.toFinset : Set R) := by
            intro x hx
            have hxS : x ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have hxP : MvPolynomial.eval x P = 0 := (Finset.mem_filter.mp hxS).2
            have htx : Fin.tail x = y := (Finset.mem_filter.mp hx).2
            have heval := MvPolynomial.eval_eq_eval_mv_eval' (Fin.tail x) (x 0) P
            rw [Fin.cons_self_tail x, hxP, htx] at heval
            exact Finset.mem_coe.mpr
              (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqy_ne).mpr heval.symm))
          calc (fib y).card
              ≤ qy.roots.toFinset.card := Finset.card_le_card_of_injOn (fun x => x 0) himg hinj
            _ ≤ qy.roots.card := Multiset.toFinset_card_le qy.roots
            _ ≤ qy.natDegree := Polynomial.card_roots' qy
            _ ≤ e := hqy_deg
      have hT_card : T_tail.card ≤ B ^ (n + 1) := by
        rw [Fintype.card_piFinset]
        calc ∏ i : Fin (n + 1), (A_tail i).card
            ≤ ∏ _i : Fin (n + 1), B := Finset.prod_le_prod (fun i _ => hA i.succ)
          _ = B ^ (n + 1) := by simp
      calc S_good.card
          ≤ (T_tail.biUnion fib).card := Finset.card_le_card hcov
        _ ≤ ∑ y ∈ T_tail, (fib y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ T_tail, e := Finset.sum_le_sum hfib_le
        _ = T_tail.card * e := by simp
        _ ≤ B ^ (n + 1) * e := Nat.mul_le_mul_right e hT_card
        _ = e * B ^ (n + 1) := by ring
    calc S.card = S_bad.card + S_good.card := hsplit
      _ ≤ (d - e) * B ^ (n + 1) + e * B ^ (n + 1) := Nat.add_le_add hbad_card hgood_card
      _ = ((d - e) + e) * B ^ (n + 1) := by ring
      _ = d * B ^ (n + 1) := by rw [Nat.sub_add_cancel he_le_d]

/-- **Section 7, Lemma 7.2 (`schwartz_zippel_box_bound`):**
Unconditional integer-box and finite-field Schwartz–Zippel zero-counting bounds:
1. Any nonzero `P ∈ ℤ[x₁, …, x_r]` (`r ≥ 1`) of total degree `≤ d` has at most `d · B^{r - 1}`
   zeros in any integer box `∏ A_i` of side `≤ B`.
2. For any prime `p`, any nonzero `P ∈ (ZMod p)[x₁, …, x_r]` (`r ≥ 1`) of total degree `≤ d`
   has at most `d · p^{r - 1}` zeros in `(ZMod p)^r`. -/
theorem schwartz_zippel_box_bound (r d B : ℕ) (hr : 1 ≤ r) :
    (∀ (P : MvPolynomial (Fin r) ℤ) (A : Fin r → Finset ℤ),
      P ≠ 0 → P.totalDegree ≤ d → (∀ i, (A i).card ≤ B) →
      ((Fintype.piFinset A).filter (fun x => MvPolynomial.eval x P = 0)).card ≤
        d * B ^ (r - 1)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (P : MvPolynomial (Fin r) (ZMod p)),
      P ≠ 0 → P.totalDegree ≤ d →
      (Finset.univ.filter (fun x : Fin r → ZMod p => MvPolynomial.eval x P = 0)).card ≤
        d * p ^ (r - 1)) := by
  cases r with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel]
    constructor
    · intro P A hP hdeg hA
      exact schwartz_zippel_domain_bound n d B P A hP hdeg hA
    · intro p hp P hP hdeg
      have h := schwartz_zippel_domain_bound (R := ZMod p) n d p P
        (fun _ => (Finset.univ : Finset (ZMod p))) hP hdeg
        (fun _ => by simp [ZMod.card p])
      have huniv : Fintype.piFinset (fun _ : Fin (n + 1) => (Finset.univ : Finset (ZMod p))) =
          Finset.univ := by
        ext x; simp
      rwa [huniv] at h

/-! ### 3. Short-Interval Sieve Exponents and Moment Transitions (Theorem 6.6 and Prop. 6.7) -/

/-- **Section 6, Theorem 6.6 and Proposition 6.7 (`short_interval_sieve_exponents`):**
Exact sieve error-exponent identities and phase transitions for `k ≥ 2`, `K ≥ 1`:
1. `u = 0` gives the `k`-free density error exponent `u + (1 - u) / k = 1 / k`.
2. Dyadic-endpoint identity `1 + (u - 1) * (1 - 1 / k) = u + (1 - u) / k` and normalized
   convergence exponent `(u + (1 - u) / k) - 1 = -(1 - u) * (1 - 1 / k)`.
3. Profinite moment threshold: `u + (1 - u) / k < 1 ↔ u < 1`.
4. Euler-product abscissa (eq. (59)): `σ > u + (1 - u) / k ↔ k * (σ - u) + u > 1`.
5. Radical-quotient power bound (eq. (55)): for `a ≥ k`, `(1 - 1 / k) * a ≤ a - 1`.
6. Crossover between `u + (1 - u) / k` and `K * u` for `K > 1`:
   `u + (1 - u) / k ≤ K * u ↔ 1 / ((K - 1) * k + 1) ≤ u`.
7. Translated moment transition at `u = 1 / K`:
   - `u < 1 / K → K * u - 1 < 0 ∧ u + (1 - u) / k - 1 < 0`;
   - `u = 1 / K → K * u - 1 = 0`;
   - `1 / K < u → 0 < K * u - 1`. -/
theorem short_interval_sieve_exponents (k : ℕ) (hk : 2 ≤ k) (K : ℝ) (hK : 1 ≤ K) :
    ((0 : ℝ) + (1 - (0 : ℝ)) / (k : ℝ) = 1 / (k : ℝ)) ∧
    (∀ u : ℝ, 1 + (u - 1) * (1 - 1 / (k : ℝ)) = u + (1 - u) / (k : ℝ) ∧
      (u + (1 - u) / (k : ℝ)) - 1 = -(1 - u) * (1 - 1 / (k : ℝ))) ∧
    (∀ u : ℝ, u + (1 - u) / (k : ℝ) < 1 ↔ u < 1) ∧
    (∀ u σ : ℝ, u + (1 - u) / (k : ℝ) < σ ↔ 1 < (k : ℝ) * (σ - u) + u) ∧
    (∀ a : ℝ, (k : ℝ) ≤ a → (1 - 1 / (k : ℝ)) * a ≤ a - 1) ∧
    (1 < K → ∀ u : ℝ, u + (1 - u) / (k : ℝ) ≤ K * u ↔ 1 / ((K - 1) * (k : ℝ) + 1) ≤ u) ∧
    (∀ u : ℝ, u < 1 / K → K * u - 1 < 0 ∧ u + (1 - u) / (k : ℝ) - 1 < 0) ∧
    (K * (1 / K) - 1 = 0) ∧
    (∀ u : ℝ, 1 / K < u → 0 < K * u - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK_pos : (0 : ℝ) < K := by linarith
  have hK_ne : K ≠ 0 := ne_of_gt hK_pos
  have h1mk : 0 < 1 - 1 / (k : ℝ) := by
    rw [sub_pos, div_lt_one hk_pos]
    linarith
  refine ⟨by ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    constructor <;> field_simp [hk_ne] <;> ring
  · intro u
    have hrew : (u + (1 - u) / (k : ℝ)) - 1 = -(1 - u) * (1 - 1 / (k : ℝ)) := by
      field_simp [hk_ne]; ring
    constructor
    · intro h
      have hneg : -(1 - u) * (1 - 1 / (k : ℝ)) < 0 := by linarith
      have hpos : 0 < (1 - u) * (1 - 1 / (k : ℝ)) := by linarith
      have : 0 < 1 - u := pos_of_mul_pos_left hpos (le_of_lt h1mk)
      linarith
    · intro hu
      have : 0 < (1 - u) * (1 - 1 / (k : ℝ)) := mul_pos (by linarith) h1mk
      linarith
  · intro u σ
    constructor
    · intro h
      have h1 : (k : ℝ) * (u + (1 - u) / (k : ℝ)) < (k : ℝ) * σ :=
        mul_lt_mul_of_pos_left h hk_pos
      have h2 : (k : ℝ) * (u + (1 - u) / (k : ℝ)) = (k : ℝ) * u + (1 - u) := by
        field_simp [hk_ne]
      linarith
    · intro h
      have h1 : (k : ℝ) * (u + (1 - u) / (k : ℝ)) < (k : ℝ) * σ := by
        have h2 : (k : ℝ) * (u + (1 - u) / (k : ℝ)) = (k : ℝ) * u + (1 - u) := by
          field_simp [hk_ne]
        linarith
      exact (mul_lt_mul_iff_right₀ hk_pos).mp h1
  · intro a ha
    have h1 : 1 ≤ a / (k : ℝ) := (one_le_div hk_pos).mpr ha
    have hrew : (1 - 1 / (k : ℝ)) * a = a - a / (k : ℝ) := by ring
    linarith
  · intro hK_gt u
    have hden_pos : 0 < (K - 1) * (k : ℝ) + 1 := by nlinarith
    rw [div_le_iff₀ hden_pos]
    constructor
    · intro h
      have h1 := mul_le_mul_of_nonneg_left h (le_of_lt hk_pos)
      have h2 : (k : ℝ) * (u + (1 - u) / (k : ℝ)) = (k : ℝ) * u + (1 - u) := by
        field_simp [hk_ne]
      nlinarith
    · intro h
      have h1 : (k : ℝ) * (u + (1 - u) / (k : ℝ)) ≤ (k : ℝ) * (K * u) := by
        have h2 : (k : ℝ) * (u + (1 - u) / (k : ℝ)) = (k : ℝ) * u + (1 - u) := by
          field_simp [hk_ne]
        nlinarith
      exact (mul_le_mul_iff_right₀ hk_pos).mp h1
  · intro u hu
    have hKu : K * u < 1 := by
      have := mul_lt_mul_of_pos_left hu hK_pos
      rwa [mul_one_div_cancel hK_ne] at this
    have hu1 : u < 1 := by
      have hdiv_le : 1 / K ≤ 1 := (div_le_one hK_pos).mpr hK
      linarith
    have h2 : u + (1 - u) / (k : ℝ) < 1 := by
      have hrew : (u + (1 - u) / (k : ℝ)) - 1 = -(1 - u) * (1 - 1 / (k : ℝ)) := by
        field_simp [hk_ne]; ring
      have : 0 < (1 - u) * (1 - 1 / (k : ℝ)) := mul_pos (by linarith) h1mk
      linarith
    exact ⟨by linarith, by linarith⟩
  · field_simp [hK_ne]
    ring
  · intro u hu
    have := mul_lt_mul_of_pos_left hu hK_pos
    rw [mul_one_div_cancel hK_ne] at this
    linarith

/-! ### 4. Uniform Contact Height Split (Section 7, Theorem 7.4) -/

/-- **Section 7, Theorem 7.4 (`contact_height_split`):**
1. Exact height-split inequality keeping `C₁` independent of `n`:
   `(n + 1) h(s) = n h(s) + h(s) ≤ n log H + C log B + log 2` whenever
   `h(s) ≤ log H` and `h(s) ≤ C log B + log 2`.
2. Combining with `h(t) ≤ C log B` and `h_base ≤ C_M log B + C_err` yields
   `-h_{K_Y} + h_A ≤ n log H + (C_M + 4 C) log B + log 2 + C_err` with `C₁ = C_M + 4 C`
   completely independent of `n`.
3. For `n ε > C₀ + C₁ + 1` and `B > 1`, the contradiction margin
   `n (log H + ε log B) > n log H + (C₀ + C₁) log B + log B` holds. -/
theorem contact_height_split (n : ℕ) (h_s h_t H B C C_M C_err C₀ ε : ℝ)
    (hhs_H : h_s ≤ Real.log H)
    (hhs_B : h_s ≤ C * Real.log B + Real.log 2)
    (hht_B : h_t ≤ C * Real.log B)
    (hB_gt1 : 1 < B) :
    (((n : ℝ) + 1) * h_s = (n : ℝ) * h_s + h_s) ∧
    (((n : ℝ) + 1) * h_s ≤ (n : ℝ) * Real.log H + C * Real.log B + Real.log 2) ∧
    (∀ h_base neg_hKY_add_hA : ℝ,
      h_base ≤ C_M * Real.log B + C_err →
      neg_hKY_add_hA ≤ h_base + 3 * h_t + ((n : ℝ) + 1) * h_s →
      neg_hKY_add_hA ≤
        (n : ℝ) * Real.log H + (C_M + 4 * C) * Real.log B + Real.log 2 + C_err) ∧
    (C₀ + (C_M + 4 * C) + 1 < (n : ℝ) * ε →
      (n : ℝ) * Real.log H + (C₀ + (C_M + 4 * C)) * Real.log B + Real.log B <
        (n : ℝ) * (Real.log H + ε * Real.log B)) := by
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlogB_pos : 0 < Real.log B := Real.log_pos hB_gt1
  have hsplit : ((n : ℝ) + 1) * h_s = (n : ℝ) * h_s + h_s := by ring
  have hbound : ((n : ℝ) + 1) * h_s ≤ (n : ℝ) * Real.log H + C * Real.log B + Real.log 2 := by
    have hn_mul : (n : ℝ) * h_s ≤ (n : ℝ) * Real.log H :=
      mul_le_mul_of_nonneg_left hhs_H hn_nonneg
    linarith
  refine ⟨hsplit, hbound, ?_, ?_⟩
  · intro h_base neg_hKY_add_hA hbase htot
    linarith
  · intro hmargin
    nlinarith

/-! ### 5. Multivariate Sieve Error Exponent and Tail-to-TV Bound (Theorem 7.8 and Cor. 7.9) -/

/-- **Section 7, Theorem 7.8 and Corollary 7.9 (`multivariate_sieve_error_exponent`):**
For `k ≥ 2` and `γ = 1 - 1 / k`:
1. Tail-to-TV exponent `-γ = -1 + 1 / k` and box-count exponent `D + (-γ) = D - 1 + 1 / k`.
2. Truncated comparison bound (Theorem 7.8, Step 4): for `0 < 2 η < γ` and `B, M > 0`,
   `min B M ≤ B ^ (1 - γ + 2 * η) * M ^ (γ - 2 * η)` and
   `B⁻¹ * B ^ (1 - γ + 2 * η) = B ^ (-1 + 1 / k + 2 * η)`.
3. Good-prime Euler factor convergence exponents (Theorem 7.7): for `0 < η < γ`,
   - the moment exponent `γ - η` is strictly positive;
   - if `a ≥ k`, `1 + k * η ≤ a * (1 / k + η)`;
   - if `1 ≤ a`, `1 + 1 / k + η ≤ 1 + a * (1 / k + η)`;
   - hence both exceed `1 + min (k * η) (1 / k + η) > 1`. -/
theorem multivariate_sieve_error_exponent (D k : ℕ) (hk : 2 ≤ k) :
    let γ : ℝ := 1 - 1 / (k : ℝ)
    (-γ = -1 + 1 / (k : ℝ)) ∧
    ((D : ℝ) + (-γ) = (D : ℝ) - 1 + 1 / (k : ℝ)) ∧
    (∀ η B M : ℝ, 0 < η → 2 * η < γ → 0 < B → 0 < M →
      min B M ≤ B ^ (1 - γ + 2 * η) * M ^ (γ - 2 * η) ∧
      B⁻¹ * B ^ (1 - γ + 2 * η) = B ^ (-1 + 1 / (k : ℝ) + 2 * η)) ∧
    (∀ η : ℝ, 0 < η → η < γ →
      0 < γ - η ∧
      0 < min ((k : ℝ) * η) (1 / (k : ℝ) + η) ∧
      (∀ a : ℝ, (k : ℝ) ≤ a → 1 + min ((k : ℝ) * η) (1 / (k : ℝ) + η) ≤ a * (1 / (k : ℝ) + η)) ∧
      (∀ a : ℝ, 1 ≤ a → 1 + min ((k : ℝ) * η) (1 / (k : ℝ) + η) ≤ 1 + a * (1 / (k : ℝ) + η))) ∧
    ((1 : ℝ) / 2 ≤ γ) := by
  dsimp only
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine ⟨by ring, by ring, ?_, ?_, ?_⟩
  · intro η B M hη h2η hB_pos hM_pos
    have hmin_pos : 0 < min B M := lt_min hB_pos hM_pos
    set α : ℝ := 1 - (1 - 1 / (k : ℝ)) + 2 * η
    set β : ℝ := (1 - 1 / (k : ℝ)) - 2 * η
    have hα_pos : 0 ≤ α := by
      dsimp [α]
      have : 0 < 1 / (k : ℝ) := div_pos one_pos hk_pos
      linarith
    have hβ_pos : 0 ≤ β := by
      dsimp [β]
      linarith
    have hsum1 : α + β = 1 := by dsimp [α, β]; ring
    constructor
    · calc min B M
          = (min B M) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ = (min B M) ^ (α + β) := by rw [hsum1]
        _ = (min B M) ^ α * (min B M) ^ β := Real.rpow_add hmin_pos α β
        _ ≤ B ^ α * M ^ β :=
            mul_le_mul (Real.rpow_le_rpow (le_of_lt hmin_pos) (min_le_left B M) hα_pos)
              (Real.rpow_le_rpow (le_of_lt hmin_pos) (min_le_right B M) hβ_pos)
              (Real.rpow_nonneg (le_of_lt hmin_pos) β)
              (Real.rpow_nonneg (le_of_lt hB_pos) α)
    · rw [← Real.rpow_neg_one B, ← Real.rpow_add hB_pos]
      congr 1
      ring
  · intro η hη hη_lt
    have hmin_pos : 0 < min ((k : ℝ) * η) (1 / (k : ℝ) + η) :=
      lt_min (mul_pos hk_pos hη) (by positivity)
    refine ⟨sub_pos.mpr hη_lt, hmin_pos, ?_, ?_⟩
    · intro a ha
      have h1 : 1 + (k : ℝ) * η ≤ a * (1 / (k : ℝ) + η) := by
        have hpos : 0 < 1 / (k : ℝ) + η := by positivity
        have hmul : (k : ℝ) * (1 / (k : ℝ) + η) ≤ a * (1 / (k : ℝ) + η) :=
          mul_le_mul_of_nonneg_right ha (le_of_lt hpos)
        have heq : (k : ℝ) * (1 / (k : ℝ) + η) = 1 + (k : ℝ) * η := by
          field_simp [hk_ne]
        linarith
      linarith [min_le_left ((k : ℝ) * η) (1 / (k : ℝ) + η)]
    · intro a ha
      have hpos : 0 < 1 / (k : ℝ) + η := by positivity
      have h1 : 1 * (1 / (k : ℝ) + η) ≤ a * (1 / (k : ℝ) + η) :=
        mul_le_mul_of_nonneg_right ha (le_of_lt hpos)
      linarith [min_le_right ((k : ℝ) * η) (1 / (k : ℝ) + η)]
  · have hinv : 1 / (k : ℝ) ≤ (1 : ℝ) / 2 := one_div_le_one_div_of_le (by norm_num) hk_ge2
    linarith

end AdelicLogarithmsAndKFreeSieves
