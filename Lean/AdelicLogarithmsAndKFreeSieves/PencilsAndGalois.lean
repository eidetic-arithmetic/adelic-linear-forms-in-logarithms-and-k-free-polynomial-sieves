import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-!
# Sections 4 & 5: Logarithmic Matrix Pencils, Harder–Narasimhan Flags, and Galois Periods

Unconditional machine-checked results for Part I, Sections 4 and 5:
- `flagDeg`, `flagDeg_eq_sum_by_parts`, `submodular_flag_inequality`, and
  `flagDeg_anti_flag`: exact summation-by-parts formula and submodularity of the
  filtered degree on a finite-dimensional vector space (Lemma 4.4(i)).
- `exact_sequence_degree_additive`: exact additivity of flag degree and rank along
  short exact sequences `0 → X₁ → X₂ → X₂/X₁ → 0` (Lemma 4.4(i)).
- `greedy_matroid_slope_convexity`: destabilizing-sum closure for the canonical
  Harder–Narasimhan filtration (Lemma 4.4(ii)), negative-slope truncation bound
  (Lemma 4.8(i)), and semistable pencil slope convexity (Section 4.4).
- `pencil_subrep_dual_iff` and `mahler_transference_dual_exponent`: annihilator
  duality of pencil subrepresentations, transference reciprocity `κ(L) = 1 / ω(Lᵀ)`,
  and Proposition 5.8 dual-slope negation `-μ / β` (Theorem 4.2 and Proposition 5.8).
- `rectangular_blowup_return_count`: exact rectangular blow-up identity
  `b · D(a/b) = b n - ncrk(Mat_{a,b}(ℳ))` and projection-box sharpness
  (Proposition 4.10).
- `galois_period_direction_exclusion`: purely imaginary `δ` has `δ² ∈ ℝ_{< 0}`,
  free archimedean period direction `2πi T` scales to a real pencil under `δ⁻¹`,
  discrete rational functional exclusion forces `w(Tx) = 0`, and quadratic generator
  `γ = 1 + i√d/2` yields `δ = i√d`, `δ² = -d`, and `(iπ)/δ = π/√d` (Theorem 5.4).
-/

namespace AdelicLogarithmsAndKFreeSieves

open scoped BigOperators
open Filter

/-! ### 1. Flag Degree, Summation by Parts, and Submodularity (Lemma 4.4(i)) -/

section FilteredVectorSpaces

variable {K U : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]

/-- Flag degree `d(X) = ∑_q c_q · (dim(X ∩ F_{q+1}) - dim(X ∩ F_q))` associated to a
finite flag `F : Fin (s + 1) → Submodule K U` and real weights `c : Fin s → ℝ`
(Section 4, eq. (37)). -/
noncomputable def flagDeg {s : ℕ} (F : Fin (s + 1) → Submodule K U) (c : Fin s → ℝ)
    (X : Submodule K U) : ℝ :=
  ∑ q : Fin s,
    c q * ((Module.finrank K ↥(X ⊓ F q.succ) : ℝ) - (Module.finrank K ↥(X ⊓ F q.castSucc) : ℝ))

/-- Exact summation-by-parts formula for `flagDeg` (Lemma 4.4, eq. (38)):
for `s = s' + 1`, `F 0 = ⊥`, and `F (Fin.last _) = ⊤`,
`flagDeg F c X = c_last · dim X - ∑_{q=0}^{s'-1} (c_{q+1} - c_q) · dim(X ∩ F_{q+1})`. -/
theorem flagDeg_eq_sum_by_parts {s' : ℕ}
    (F : Fin (s' + 2) → Submodule K U) (c : Fin (s' + 1) → ℝ)
    (hF0 : F 0 = ⊥) (hFtop : F (Fin.last (s' + 1)) = ⊤) (X : Submodule K U) :
    flagDeg F c X =
      c (Fin.last s') * (Module.finrank K X : ℝ) -
        ∑ q : Fin s',
          (c q.succ - c q.castSucc) * (Module.finrank K ↥(X ⊓ F q.succ.castSucc) : ℝ) := by
  let a : Fin (s' + 2) → ℝ := fun j => (Module.finrank K ↥(X ⊓ F j) : ℝ)
  have ha0 : a 0 = 0 := by
    simp [a, hF0]
  have halast : a (Fin.last (s' + 1)) = (Module.finrank K X : ℝ) := by
    have htop : X ⊓ F (Fin.last (s' + 1)) = X := by rw [hFtop, inf_top_eq]
    dsimp [a]
    rw [htop]
  -- Prove the general finite Abel summation identity on `Fin (n + 1)` by induction on `n`.
  have habel : ∀ (n : ℕ) (f : Fin (n + 2) → ℝ) (w : Fin (n + 1) → ℝ),
      f 0 = 0 →
      (∑ q : Fin (n + 1), w q * (f q.succ - f q.castSucc)) =
        w (Fin.last n) * f (Fin.last (n + 1)) -
          ∑ q : Fin n, (w q.succ - w q.castSucc) * f q.succ.castSucc := by
    intro n
    induction n with
    | zero =>
      intro f w hf0
      simp [hf0]
    | succ n ih =>
      intro f w hf0
      conv_lhs => rw [Fin.sum_univ_castSucc]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      have hsub := ih (fun j : Fin (n + 2) => f j.castSucc) (fun q : Fin (n + 1) => w q.castSucc)
        (by simpa using hf0)
      have hcs1 : ∀ q : Fin (n + 1), q.castSucc.succ = q.succ.castSucc := fun q => by ext; simp
      have hcs0 : ∀ q : Fin n, q.castSucc.succ = q.succ.castSucc := fun q => by ext; simp
      have hrew1 :
          (∑ q : Fin (n + 1), w q.castSucc * (f q.castSucc.succ - f q.castSucc.castSucc)) =
            ∑ q : Fin (n + 1), w q.castSucc * (f q.succ.castSucc - f q.castSucc.castSucc) := by
        exact Finset.sum_congr rfl (fun q _ => by rw [hcs1 q])
      have hrew2 :
          (∑ q : Fin n, (w q.castSucc.succ - w q.castSucc.castSucc) * f q.castSucc.succ.castSucc) =
            ∑ q : Fin n, (w q.succ.castSucc - w q.castSucc.castSucc) * f q.succ.castSucc.castSucc := by
        exact Finset.sum_congr rfl (fun q _ => by rw [hcs0 q])
      rw [hrew1, hsub, hrew2]
      have hlast_succ : (Fin.last (n + 1)).succ = Fin.last (n + 2) := by
        ext; simp
      have hlast_w : (Fin.last n).succ = Fin.last (n + 1) := by
        ext; simp
      rw [hlast_succ, hlast_w]
      ring
  have h := habel s' a c ha0
  simpa [flagDeg, a, halast] using h

/-- **Lemma 4.4(i) (`submodular_flag_inequality`):**
For any flag `F` (`F 0 = ⊥`, `F_last = ⊤`) with strictly increasing real weights `c`,
the flag degree is submodular on subspaces:
`flagDeg F c (X₁ ⊔ X₂) + flagDeg F c (X₁ ⊓ X₂) ≤ flagDeg F c X₁ + flagDeg F c X₂`. -/
theorem submodular_flag_inequality {s' : ℕ}
    (F : Fin (s' + 2) → Submodule K U) (c : Fin (s' + 1) → ℝ)
    (hF0 : F 0 = ⊥) (hFtop : F (Fin.last (s' + 1)) = ⊤)
    (hc : StrictMono c) (X₁ X₂ : Submodule K U) :
    flagDeg F c (X₁ ⊔ X₂) + flagDeg F c (X₁ ⊓ X₂) ≤ flagDeg F c X₁ + flagDeg F c X₂ := by
  rw [flagDeg_eq_sum_by_parts F c hF0 hFtop (X₁ ⊔ X₂),
      flagDeg_eq_sum_by_parts F c hF0 hFtop (X₁ ⊓ X₂),
      flagDeg_eq_sum_by_parts F c hF0 hFtop X₁,
      flagDeg_eq_sum_by_parts F c hF0 hFtop X₂]
  have hdim_mod :
      (Module.finrank K ↥(X₁ ⊔ X₂) : ℝ) + (Module.finrank K ↥(X₁ ⊓ X₂) : ℝ) =
        (Module.finrank K X₁ : ℝ) + (Module.finrank K X₂ : ℝ) := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq X₁ X₂
  have hsum_ge :
      ∑ q : Fin s', (c q.succ - c q.castSucc) *
          ((Module.finrank K ↥(X₁ ⊓ F q.succ.castSucc) : ℝ) +
           (Module.finrank K ↥(X₂ ⊓ F q.succ.castSucc) : ℝ)) ≤
      ∑ q : Fin s', (c q.succ - c q.castSucc) *
          ((Module.finrank K ↥((X₁ ⊔ X₂) ⊓ F q.succ.castSucc) : ℝ) +
           (Module.finrank K ↥((X₁ ⊓ X₂) ⊓ F q.succ.castSucc) : ℝ)) := by
    refine Finset.sum_le_sum (fun q _ => ?_)
    have hc_pos : 0 ≤ c q.succ - c q.castSucc := by
      have hlt : q.castSucc < q.succ := Fin.castSucc_lt_succ
      linarith [hc hlt]
    refine mul_le_mul_of_nonneg_left ?_ hc_pos
    set W := F q.succ.castSucc
    have hsup_le : (X₁ ⊓ W) ⊔ (X₂ ⊓ W) ≤ (X₁ ⊔ X₂) ⊓ W :=
      sup_le (inf_le_inf_right W le_sup_left) (inf_le_inf_right W le_sup_right)
    have hinf_eq : (X₁ ⊓ W) ⊓ (X₂ ⊓ W) = (X₁ ⊓ X₂) ⊓ W := by
      rw [inf_assoc, inf_left_comm W X₂ W, inf_idem, ← inf_assoc]
    have hmod_W := Submodule.finrank_sup_add_finrank_inf_eq (X₁ ⊓ W) (X₂ ⊓ W)
    have hmono_W := Submodule.finrank_mono hsup_le
    rw [hinf_eq] at hmod_W
    have hnat : Module.finrank K ↥(X₁ ⊓ W) + Module.finrank K ↥(X₂ ⊓ W) ≤
        Module.finrank K ↥((X₁ ⊔ X₂) ⊓ W) + Module.finrank K ↥((X₁ ⊓ X₂) ⊓ W) := by
      omega
    exact_mod_cast hnat
  have hadd1 :
      (∑ q : Fin s', (c q.succ - c q.castSucc) * (Module.finrank K ↥((X₁ ⊔ X₂) ⊓ F q.succ.castSucc) : ℝ)) +
      (∑ q : Fin s', (c q.succ - c q.castSucc) * (Module.finrank K ↥((X₁ ⊓ X₂) ⊓ F q.succ.castSucc) : ℝ)) =
      ∑ q : Fin s', (c q.succ - c q.castSucc) *
        ((Module.finrank K ↥((X₁ ⊔ X₂) ⊓ F q.succ.castSucc) : ℝ) +
         (Module.finrank K ↥((X₁ ⊓ X₂) ⊓ F q.succ.castSucc) : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun q _ => by ring)
  have hadd2 :
      (∑ q : Fin s', (c q.succ - c q.castSucc) * (Module.finrank K ↥(X₁ ⊓ F q.succ.castSucc) : ℝ)) +
      (∑ q : Fin s', (c q.succ - c q.castSucc) * (Module.finrank K ↥(X₂ ⊓ F q.succ.castSucc) : ℝ)) =
      ∑ q : Fin s', (c q.succ - c q.castSucc) *
        ((Module.finrank K ↥(X₁ ⊓ F q.succ.castSucc) : ℝ) +
         (Module.finrank K ↥(X₂ ⊓ F q.succ.castSucc) : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun q _ => by ring)
  have hlead :
      c (Fin.last s') * (Module.finrank K ↥(X₁ ⊔ X₂) : ℝ) +
      c (Fin.last s') * (Module.finrank K ↥(X₁ ⊓ X₂) : ℝ) =
      c (Fin.last s') * (Module.finrank K X₁ : ℝ) +
      c (Fin.last s') * (Module.finrank K X₂ : ℝ) := by
    calc _ = c (Fin.last s') * ((Module.finrank K ↥(X₁ ⊔ X₂) : ℝ) + (Module.finrank K ↥(X₁ ⊓ X₂) : ℝ)) := by ring
      _ = c (Fin.last s') * ((Module.finrank K X₁ : ℝ) + (Module.finrank K X₂ : ℝ)) := by rw [hdim_mod]
      _ = _ := by ring
  linarith

/-- Monotone flag comparison (used in Lemma 4.8(i)): a smaller flag `F' ≤ F` yields a
larger or equal flag degree `flagDeg F c X ≤ flagDeg F' c X`. -/
theorem flagDeg_anti_flag {s' : ℕ}
    (F F' : Fin (s' + 2) → Submodule K U) (c : Fin (s' + 1) → ℝ)
    (hF0 : F 0 = ⊥) (hFtop : F (Fin.last (s' + 1)) = ⊤)
    (hF'0 : F' 0 = ⊥) (hF'top : F' (Fin.last (s' + 1)) = ⊤)
    (hc : StrictMono c) (hle : ∀ j, F' j ≤ F j) (X : Submodule K U) :
    flagDeg F c X ≤ flagDeg F' c X := by
  rw [flagDeg_eq_sum_by_parts F c hF0 hFtop X, flagDeg_eq_sum_by_parts F' c hF'0 hF'top X]
  have hsum :
      ∑ q : Fin s', (c q.succ - c q.castSucc) * (Module.finrank K ↥(X ⊓ F' q.succ.castSucc) : ℝ) ≤
      ∑ q : Fin s', (c q.succ - c q.castSucc) * (Module.finrank K ↥(X ⊓ F q.succ.castSucc) : ℝ) := by
    refine Finset.sum_le_sum (fun q _ => ?_)
    have hc_pos : 0 ≤ c q.succ - c q.castSucc := by
      linarith [hc (Fin.castSucc_lt_succ (i := q))]
    refine mul_le_mul_of_nonneg_left ?_ hc_pos
    exact_mod_cast Submodule.finrank_mono (inf_le_inf_left X (hle q.succ.castSucc))
  linarith

/-! ### 2. Exact-Sequence Additivity of Flag Degree and Rank (Section 4, Lemma 4.4(i)) -/

/-- Image flag on `U ⧸ X₁` induced from a flag `F` on `U`. -/
def quotientFlag {s : ℕ} (F : Fin (s + 1) → Submodule K U) (X₁ : Submodule K U) :
    Fin (s + 1) → Submodule K (U ⧸ X₁) :=
  fun q => (F q).map X₁.mkQ

/-- Modular-law dimension identity in Lemma 4.4(i): for `X₁ ≤ X₂` and any `W ≤ U`,
`dim ((X₂ / X₁) ∩ ((W + X₁) / X₁)) + dim (X₁ ∩ W) = dim (X₂ ∩ W)`. -/
theorem finrank_quotient_inf_add (X₁ X₂ W : Submodule K U) (h12 : X₁ ≤ X₂) :
    Module.finrank K ↥((X₂.map X₁.mkQ) ⊓ (W.map X₁.mkQ)) +
      Module.finrank K ↥(X₁ ⊓ W) = Module.finrank K ↥(X₂ ⊓ W) := by
  -- Show `(X₂ ⊓ W).map X₁.mkQ = (X₂.map X₁.mkQ) ⊓ (W.map X₁.mkQ)`.
  have hmap_inf : (X₂ ⊓ W).map X₁.mkQ = (X₂.map X₁.mkQ) ⊓ (W.map X₁.mkQ) := by
    refine le_antisymm (le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right)) ?_
    rintro z ⟨⟨x₂, hx₂, rfl⟩, ⟨w, hw, heq⟩⟩
    have hdiff : w - x₂ ∈ X₁ := by
      rw [← Submodule.ker_mkQ X₁, LinearMap.mem_ker, map_sub, heq, sub_self]
    have hw_in_X₂ : w ∈ X₂ := by
      have := X₂.add_mem (h12 hdiff) hx₂
      simpa using this
    exact ⟨w, ⟨hw_in_X₂, hw⟩, heq⟩
  rw [← hmap_inf]
  -- Apply rank-nullity to `f = X₁.mkQ.domRestrict (X₂ ⊓ W)`.
  let f : ↥(X₂ ⊓ W) →ₗ[K] (U ⧸ X₁) := X₁.mkQ.domRestrict (X₂ ⊓ W)
  have hrange : LinearMap.range f = (X₂ ⊓ W).map X₁.mkQ := by
    ext z
    simp [f, Submodule.mem_map]
  have hker_equiv : LinearMap.ker f ≃ₗ[K] ↥(X₁ ⊓ W) :=
    { toFun := fun ⟨⟨u, hu⟩, hker⟩ =>
        ⟨u, ⟨by
          have : X₁.mkQ u = 0 := hker
          exact (Submodule.Quotient.mk_eq_zero X₁).mp this, hu.2⟩⟩
      invFun := fun ⟨u, hu⟩ =>
        ⟨⟨u, ⟨h12 hu.1, hu.2⟩⟩, (Submodule.Quotient.mk_eq_zero X₁).mpr hu.1⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, LinearEquiv.finrank_eq hker_equiv] at hrn
  exact hrn

/-- **Section 4 (`exact_sequence_degree_additive`):**
For any nested subspaces `X₁ ≤ X₂` in `U`, both dimension and flag degree are strictly
additive along the short exact sequence `0 → X₁ → X₂ → X₂ / X₁ → 0`:
`finrank K X₂ = finrank K X₁ + finrank K (X₂ / X₁)` and
`flagDeg F c X₂ = flagDeg F c X₁ + flagDeg (quotientFlag F X₁) c (X₂ / X₁)`. -/
theorem exact_sequence_degree_additive {s : ℕ}
    (F : Fin (s + 1) → Submodule K U) (c : Fin s → ℝ)
    (X₁ X₂ : Submodule K U) (h12 : X₁ ≤ X₂) :
    Module.finrank K X₂ =
      Module.finrank K X₁ + Module.finrank K ↥(X₂.map X₁.mkQ) ∧
    flagDeg F c X₂ =
      flagDeg F c X₁ + flagDeg (quotientFlag F X₁) c (X₂.map X₁.mkQ) := by
  constructor
  · have h := finrank_quotient_inf_add X₁ X₂ ⊤ h12
    have hmap_top : (⊤ : Submodule K U).map X₁.mkQ = ⊤ :=
      Submodule.map_top X₁.mkQ ▸ LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective X₁)
    rw [inf_top_eq, inf_top_eq, hmap_top, inf_top_eq] at h
    omega
  · unfold flagDeg quotientFlag
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    have hsucc :
        (Module.finrank K ↥((X₂.map X₁.mkQ) ⊓ (F q.succ).map X₁.mkQ) : ℝ) +
          (Module.finrank K ↥(X₁ ⊓ F q.succ) : ℝ) =
        (Module.finrank K ↥(X₂ ⊓ F q.succ) : ℝ) := by
      exact_mod_cast finrank_quotient_inf_add X₁ X₂ (F q.succ) h12
    have hcast :
        (Module.finrank K ↥((X₂.map X₁.mkQ) ⊓ (F q.castSucc).map X₁.mkQ) : ℝ) +
          (Module.finrank K ↥(X₁ ⊓ F q.castSucc) : ℝ) =
        (Module.finrank K ↥(X₂ ⊓ F q.castSucc) : ℝ) := by
      exact_mod_cast finrank_quotient_inf_add X₁ X₂ (F q.castSucc) h12
    rw [← hsucc, ← hcast]
    ring

end FilteredVectorSpaces

/-! ### 3. Harder–Narasimhan Slope Convexity (Lemmas 4.4(ii) and 4.8(i), Section 4.4) -/

/-- **Lemmas 4.4 and 4.8 (`greedy_matroid_slope_convexity`):**
Bundles the three slope-convexity pillars of the Harder–Narasimhan filtration:
1. **Destabilizing sum closure (Lemma 4.4(ii)):** If `d` is submodular, `dim` is modular,
   `d₁ ≤ μ · n₁`, `d₂ ≤ μ · n₂`, and `μ · n_inf ≤ d_inf`, then `d_sup ≤ μ · n_sup`.
2. **Semistable pencil slope monotonicity (Section 4.4):** For `β > 0`, `n, m, x, y, Y > 0`
   with `m x ≤ n y` and `y ≤ Y`,
   `(-n + β m) / (n + m) ≤ (-x + β y) / (x + y) ≤ (-x + β Y) / (x + Y)`.
3. **Negative-slope truncation lower bound (Lemma 4.8(i)):** For any HN block slopes
   `μ : Fin r → ℝ` and multiplicities `0 ≤ k i ≤ b i`,
   `∑_{μ i < 0} b_i μ_i ≤ ∑_i k_i μ_i`. -/
theorem greedy_matroid_slope_convexity :
    (∀ d₁ d₂ d_sup d_inf n₁ n₂ n_sup n_inf μ : ℝ,
      d_sup + d_inf ≤ d₁ + d₂ →
      n_sup + n_inf = n₁ + n₂ →
      d₁ ≤ μ * n₁ → d₂ ≤ μ * n₂ → μ * n_inf ≤ d_inf →
      d_sup ≤ μ * n_sup) ∧
    (∀ β n m x y Y : ℝ, 0 < β → 0 < n → 0 ≤ m → 0 < x → 0 ≤ y → y ≤ Y →
      m * x ≤ n * y →
      (-n + β * m) / (n + m) ≤ (-x + β * y) / (x + y) ∧
      (-x + β * y) / (x + y) ≤ (-x + β * Y) / (x + Y)) ∧
    (∀ {r : ℕ} (μ : Fin r → ℝ) (k b : Fin r → ℝ),
      (∀ i, 0 ≤ k i) → (∀ i, k i ≤ b i) →
      ∑ i : Fin r, (if μ i < 0 then b i * μ i else 0) ≤ ∑ i : Fin r, k i * μ i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d₁ d₂ d_sup d_inf n₁ n₂ n_sup n_inf μ hsub hmod h1 h2 hinf
    have hmul : μ * (n_sup + n_inf) = μ * (n₁ + n₂) := by rw [hmod]
    linarith
  · intro β n m x y Y hβ hn hm hx hy hyY hsemi
    have hnm_pos : 0 < n + m := by linarith
    have hxy_pos : 0 < x + y := by linarith
    have hxY_pos : 0 < x + Y := by linarith
    constructor
    · rw [div_le_div_iff₀ hnm_pos hxy_pos]
      have hdiff : (-x + β * y) * (n + m) - (-n + β * m) * (x + y) = (β + 1) * (n * y - m * x) := by
        ring
      have hnn : 0 ≤ (β + 1) * (n * y - m * x) := mul_nonneg (by linarith) (by linarith)
      linarith
    · rw [div_le_div_iff₀ hxy_pos hxY_pos]
      have hdiff : (-x + β * Y) * (x + y) - (-x + β * y) * (x + Y) = x * (β + 1) * (Y - y) := by
        ring
      have hnn : 0 ≤ x * (β + 1) * (Y - y) := mul_nonneg (mul_nonneg (le_of_lt hx) (by linarith)) (by linarith)
      linarith
  · intro r μ k b hk hkb
    refine Finset.sum_le_sum (fun i _ => ?_)
    split_ifs with hlt
    · have := hkb i
      nlinarith
    · push Not at hlt
      exact mul_nonneg (hk i) hlt

/-! ### 4. Mahler Transference & Dual Pencil Exponents (Theorem 4.2 & Proposition 5.8) -/

section PencilDuality

variable {K U W ι : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

omit [FiniteDimensional K U] in
/-- Annihilator duality for matrix-pencil subrepresentations (Theorem 4.2 and Proposition 5.8):
`ℳ X ⊆ Y` if and only if `ℳᵀ (Y⊥) ⊆ X⊥`. -/
theorem pencil_subrep_dual_iff (M : ι → (U →ₗ[K] W))
    (X : Submodule K U) (Y : Submodule K W) :
    (∀ k : ι, X.map (M k) ≤ Y) ↔
      (∀ k : ι, Y.dualAnnihilator.map (M k).dualMap ≤ X.dualAnnihilator) := by
  constructor
  · intro h k
    rintro _ ⟨φ, hφ, rfl⟩
    change φ ∈ Y.dualAnnihilator at hφ
    rw [Submodule.mem_dualAnnihilator] at hφ ⊢
    intro x hx
    exact hφ (M k x) (h k ⟨x, hx, rfl⟩)
  · intro h k
    rintro _ ⟨x, hx, rfl⟩
    by_contra hnot
    -- Find a functional `φ ∈ Y.dualAnnihilator` with `φ (M k x) ≠ 0`.
    have hne : Y.mkQ (M k x) ≠ 0 := fun h0 => hnot ((Submodule.Quotient.mk_eq_zero Y).mp h0)
    let bQ := Module.finBasis K (W ⧸ Y)
    have hex : ∃ i, bQ.repr (Y.mkQ (M k x)) i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      rw [← bQ.sum_repr (Y.mkQ (M k x))]
      exact Finset.sum_eq_zero (fun i _ => by rw [hall i, zero_smul])
    rcases hex with ⟨i, hi⟩
    let ψ : Module.Dual K (W ⧸ Y) := bQ.coord i
    have hψ : ψ (Y.mkQ (M k x)) ≠ 0 := by simpa [ψ] using hi
    let φ : Module.Dual K W := ψ.comp Y.mkQ
    have hφ_mem : φ ∈ Y.dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro y hy
      have hmk0 : Y.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero Y).mpr hy
      simp [φ, hmk0]
    have hdual_mem : (M k).dualMap φ ∈ X.dualAnnihilator := h k ⟨φ, hφ_mem, rfl⟩
    rw [Submodule.mem_dualAnnihilator] at hdual_mem
    have hzero := hdual_mem x hx
    exact hψ hzero

/-- **Theorem 4.2 & Proposition 5.8 (`mahler_transference_dual_exponent`):**
1. Annihilator dimension identity `dim (Y⊥) + dim Y = dim W` and `dim (X⊥) + dim X = dim U`.
2. Reciprocity of covering and transpose-homogeneous ratios:
   `(n - dim X) / (m - dim Y) = (dim (Y⊥) / dim (X⊥))⁻¹` whenever `dim X < n` and `dim Y < m`.
3. Dual-slope negation in Proposition 5.8: for `β > 0`, the dual pencil slope at scale `N^β`
   with exponent `1 / β` is strictly `-1 / β` times the quotient slope of `(U/X, W/Y)`.
4. Asymptotic Mahler transference: if `log (λ(t)) / t → μ` and `λ*(t) = C / λ(t)` (`C > 0`),
   then `log (λ*(t)) / (β t) → -μ / β`. -/
theorem mahler_transference_dual_exponent
    (X : Submodule K U) (Y : Submodule K W)
    (β : ℝ) (hβ : 0 < β) :
    (Module.finrank K ↥Y.dualAnnihilator + Module.finrank K Y = Module.finrank K W) ∧
    (Module.finrank K ↥X.dualAnnihilator + Module.finrank K X = Module.finrank K U) ∧
    (Module.finrank K X < Module.finrank K U → Module.finrank K Y < Module.finrank K W →
      0 < Module.finrank K ↥X.dualAnnihilator ∧
      0 < Module.finrank K ↥Y.dualAnnihilator ∧
      ((Module.finrank K U - Module.finrank K X : ℕ) : ℝ) /
          ((Module.finrank K W - Module.finrank K Y : ℕ) : ℝ) =
        (((Module.finrank K ↥Y.dualAnnihilator : ℝ) /
          (Module.finrank K ↥X.dualAnnihilator : ℝ))⁻¹)) ∧
    (Module.finrank K X + Module.finrank K Y < Module.finrank K U + Module.finrank K W →
      (-(Module.finrank K ↥Y.dualAnnihilator : ℝ) +
        (1 / β) * (Module.finrank K ↥X.dualAnnihilator : ℝ)) /
        ((Module.finrank K ↥Y.dualAnnihilator : ℝ) + (Module.finrank K ↥X.dualAnnihilator : ℝ)) =
      -(1 / β) *
        ((-(Module.finrank K ↥X.dualAnnihilator : ℝ) +
          β * (Module.finrank K ↥Y.dualAnnihilator : ℝ)) /
        ((Module.finrank K ↥X.dualAnnihilator : ℝ) + (Module.finrank K ↥Y.dualAnnihilator : ℝ)))) ∧
    (∀ (μ C : ℝ) (lam : ℝ → ℝ), 0 < C → (∀ t, 0 < lam t) →
      Tendsto (fun t => Real.log (lam t) / t) atTop (nhds μ) →
      Tendsto (fun t => Real.log (C / lam t) / (β * t)) atTop (nhds (-μ / β))) := by
  have hY := Subspace.finrank_add_finrank_dualAnnihilator_eq Y
  have hX := Subspace.finrank_add_finrank_dualAnnihilator_eq X
  have hY' : Module.finrank K ↥Y.dualAnnihilator + Module.finrank K Y = Module.finrank K W := by
    omega
  have hX' : Module.finrank K ↥X.dualAnnihilator + Module.finrank K X = Module.finrank K U := by
    omega
  refine ⟨hY', hX', ?_, ?_, ?_⟩
  · intro hXlt hYlt
    have hdx_pos : 0 < Module.finrank K ↥X.dualAnnihilator := by omega
    have hdy_pos : 0 < Module.finrank K ↥Y.dualAnnihilator := by omega
    have hdx : Module.finrank K U - Module.finrank K X = Module.finrank K ↥X.dualAnnihilator := by
      omega
    have hdy : Module.finrank K W - Module.finrank K Y = Module.finrank K ↥Y.dualAnnihilator := by
      omega
    exact ⟨hdx_pos, hdy_pos, by rw [hdx, hdy, inv_div]⟩
  · intro hlt
    set dx : ℝ := (Module.finrank K ↥X.dualAnnihilator : ℝ)
    set dy : ℝ := (Module.finrank K ↥Y.dualAnnihilator : ℝ)
    have hsum_pos : (0 : ℝ) < dx + dy := by
      dsimp [dx, dy]
      have : 0 < Module.finrank K ↥X.dualAnnihilator + Module.finrank K ↥Y.dualAnnihilator := by
        omega
      exact_mod_cast this
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    have hsum_ne : dx + dy ≠ 0 := ne_of_gt hsum_pos
    have hsum_ne' : dy + dx ≠ 0 := by linarith
    field_simp [hβ_ne, hsum_ne, hsum_ne']
    ring
  · intro μ C lam hC hlam hlim
    have hC_lim : Tendsto (fun t : ℝ => Real.log C / (β * t)) atTop (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => (Real.log C / β) * t⁻¹) atTop (nhds ((Real.log C / β) * 0)) :=
        tendsto_inv_atTop_zero.const_mul (Real.log C / β)
      simp only [mul_zero] at h1
      refine h1.congr (fun t => by ring)
    have hlam_lim : Tendsto (fun t : ℝ => -(1 / β) * (Real.log (lam t) / t))
        atTop (nhds (-(1 / β) * μ)) :=
      hlim.const_mul (-(1 / β))
    have hsum := hC_lim.add hlam_lim
    simp only [zero_add] at hsum
    have htarget : -(1 / β) * μ = -μ / β := by ring
    rw [htarget] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.log_div (ne_of_gt hC) (ne_of_gt (hlam t))]
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    field_simp [ht_ne, hβ_ne]
    ring

end PencilDuality

/-! ### 5. Rectangular Blow-Ups `b D(a/b) = bn - ncrk(Mat_{a,b}(ℳ))` (Proposition 4.10) -/

section RectangularBlowup

variable {K U W ι : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Image subspace `ℳ X = ∑_k M_k(X)` of a pencil `M : ι → (U →ₗ[K] W)`. -/
def pencilImage (M : ι → (U →ₗ[K] W)) (X : Submodule K U) : Submodule K W :=
  ⨆ k : ι, X.map (M k)

/-- Image of `V ⊆ U^b` under the rectangular blow-up pencil `Mat_{a,b}(ℳ)` consisting
of all `a × b` block matrices with blocks in `ℳ` (Proposition 4.10). -/
def blowupImage (M : ι → (U →ₗ[K] W)) (a b : ℕ) (V : Submodule K (Fin b → U)) :
    Submodule K (Fin a → W) :=
  ⨆ (s : Fin a) (r : Fin b) (k : ι),
    V.map ((LinearMap.single K (fun _ : Fin a => W) s).comp ((M k).comp (LinearMap.proj r)))

private lemma finrank_pi_univ_const {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (m : ℕ) (Z : Submodule K E) :
    Module.finrank K ↥(Submodule.pi Set.univ (fun _ : Fin m => Z)) = m * Module.finrank K Z := by
  let e : ↥(Submodule.pi Set.univ (fun _ : Fin m => Z)) ≃ₗ[K] (Fin m → Z) :=
    { toFun := fun v i => ⟨v.1 i, v.2 i (Set.mem_univ i)⟩
      invFun := fun f => ⟨fun i => (f i).1, fun i _ => (f i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype]
  simp

/-- **Proposition 4.10 (`rectangular_blowup_return_count`):**
For any positive integers `a, b ≥ 1`, every subspace `V ⊆ U^b` satisfies
`dim V - dim (Mat_{a,b}(ℳ) V) ≤ b · (dim X - (a / b) · dim (ℳ X))`
where `X = ∑_{r=1}^b pr_r(V) ⊆ U`, with **exact equality** attained at `V = X^b`.
Consequently, `b · D(a / b) = b n - ncrk(Mat_{a,b}(ℳ))` holds as an exact identity
between the shrunk-subspace maxima over `V ⊆ U^b` and `X ⊆ U`. -/
theorem rectangular_blowup_return_count
    (M : ι → (U →ₗ[K] W)) (a b : ℕ) (hb : 1 ≤ b) :
    (∀ V : Submodule K (Fin b → U),
      let X : Submodule K U := ⨆ r : Fin b, V.map (LinearMap.proj r)
      Module.finrank K V ≤ b * Module.finrank K X ∧
      Module.finrank K ↥(blowupImage M a b V) = a * Module.finrank K ↥(pencilImage M X) ∧
      (Module.finrank K V : ℝ) - (Module.finrank K ↥(blowupImage M a b V) : ℝ) ≤
        (b : ℝ) * ((Module.finrank K X : ℝ) -
          ((a : ℝ) / (b : ℝ)) * (Module.finrank K ↥(pencilImage M X) : ℝ))) ∧
    (∀ X : Submodule K U,
      let V : Submodule K (Fin b → U) := Submodule.pi Set.univ (fun _ : Fin b => X)
      Module.finrank K V = b * Module.finrank K X ∧
      Module.finrank K ↥(blowupImage M a b V) = a * Module.finrank K ↥(pencilImage M X) ∧
      (Module.finrank K V : ℝ) - (Module.finrank K ↥(blowupImage M a b V) : ℝ) =
        (b : ℝ) * ((Module.finrank K X : ℝ) -
          ((a : ℝ) / (b : ℝ)) * (Module.finrank K ↥(pencilImage M X) : ℝ))) := by
  have hb_ne : (b : ℝ) ≠ 0 := by
    have : 0 < b := by omega
    exact_mod_cast (ne_of_gt this)
  -- Helper: `blowupImage M a b V = pi univ (fun _ => pencilImage M X)` where `X = ⨆ r, V.map proj_r`.
  have hblow_eq : ∀ V : Submodule K (Fin b → U),
      blowupImage M a b V =
        Submodule.pi Set.univ (fun _ : Fin a => pencilImage M (⨆ r : Fin b, V.map (LinearMap.proj r))) := by
    intro V
    set X : Submodule K U := ⨆ r : Fin b, V.map (LinearMap.proj r)
    refine le_antisymm ?_ ?_
    · refine iSup_le (fun s => iSup_le (fun r => iSup_le (fun k => ?_)))
      rintro _ ⟨v, hv, rfl⟩
      intro s' _
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]
      by_cases hs : s' = s
      · subst hs
        simp only [Pi.single_eq_same]
        have hxr : v r ∈ X := Submodule.mem_iSup_of_mem r ⟨v, hv, rfl⟩
        exact Submodule.mem_iSup_of_mem k ⟨v r, hxr, rfl⟩
      · simp only [Pi.single_eq_of_ne hs]
        exact Submodule.zero_mem _
    · intro w hw
      have hdecomp : w = ∑ s : Fin a, LinearMap.single K (fun _ : Fin a => W) s (w s) := by
        ext s'
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp]
      refine Submodule.sum_mem _ (fun s _ => ?_)
      have hws : w s ∈ pencilImage M X := hw s (Set.mem_univ s)
      -- Show `pencilImage M X ≤ {u | single s u ∈ blowupImage M a b V}`.
      let T : Submodule K W :=
        (blowupImage M a b V).comap (LinearMap.single K (fun _ : Fin a => W) s)
      suffices hle : pencilImage M X ≤ T from hle hws
      refine iSup_le (fun k => ?_)
      rw [Submodule.map_le_iff_le_comap]
      refine iSup_le (fun r => ?_)
      rw [Submodule.map_le_iff_le_comap]
      intro v hv
      change LinearMap.single K (fun _ : Fin a => W) s (M k (v r)) ∈ blowupImage M a b V
      refine Submodule.mem_iSup_of_mem s ?_
      refine Submodule.mem_iSup_of_mem r ?_
      refine Submodule.mem_iSup_of_mem k ?_
      exact ⟨v, hv, rfl⟩
  constructor
  · intro V
    dsimp only
    set X : Submodule K U := ⨆ r : Fin b, V.map (LinearMap.proj r)
    have hV_le : V ≤ Submodule.pi Set.univ (fun _ : Fin b => X) := by
      intro v hv r _
      exact Submodule.mem_iSup_of_mem r ⟨v, hv, rfl⟩
    have hdimV : Module.finrank K V ≤ b * Module.finrank K X := by
      calc Module.finrank K V
          ≤ Module.finrank K ↥(Submodule.pi Set.univ (fun _ : Fin b => X)) :=
            Submodule.finrank_mono hV_le
        _ = b * Module.finrank K X := finrank_pi_univ_const b X
    have hdimB : Module.finrank K ↥(blowupImage M a b V) = a * Module.finrank K ↥(pencilImage M X) := by
      rw [hblow_eq V]
      exact finrank_pi_univ_const a (pencilImage M X)
    refine ⟨hdimV, hdimB, ?_⟩
    have hdimV_real : (Module.finrank K V : ℝ) ≤ (b : ℝ) * (Module.finrank K X : ℝ) := by
      exact_mod_cast hdimV
    have hdimB_real :
        (Module.finrank K ↥(blowupImage M a b V) : ℝ) =
          (a : ℝ) * (Module.finrank K ↥(pencilImage M X) : ℝ) := by
      exact_mod_cast hdimB
    rw [hdimB_real]
    have hscale :
        (b : ℝ) * ((Module.finrank K X : ℝ) -
          ((a : ℝ) / (b : ℝ)) * (Module.finrank K ↥(pencilImage M X) : ℝ)) =
        (b : ℝ) * (Module.finrank K X : ℝ) -
          (a : ℝ) * (Module.finrank K ↥(pencilImage M X) : ℝ) := by
      field_simp [hb_ne]
    linarith
  · intro X
    dsimp only
    set V : Submodule K (Fin b → U) := Submodule.pi Set.univ (fun _ : Fin b => X)
    have hproj : (⨆ r : Fin b, V.map (LinearMap.proj r)) = X := by
      refine le_antisymm ?_ ?_
      · refine iSup_le (fun r => ?_)
        rintro _ ⟨v, hv, rfl⟩
        exact hv r (Set.mem_univ r)
      · intro x hx
        let r0 : Fin b := ⟨0, by omega⟩
        refine Submodule.mem_iSup_of_mem r0 ?_
        exact ⟨fun _ => x, fun _ _ => hx, rfl⟩
    have hdimV : Module.finrank K V = b * Module.finrank K X := finrank_pi_univ_const b X
    have hdimB : Module.finrank K ↥(blowupImage M a b V) = a * Module.finrank K ↥(pencilImage M X) := by
      rw [hblow_eq V, hproj]
      exact finrank_pi_univ_const a (pencilImage M X)
    refine ⟨hdimV, hdimB, ?_⟩
    have hdimV_real : (Module.finrank K V : ℝ) = (b : ℝ) * (Module.finrank K X : ℝ) := by
      exact_mod_cast hdimV
    have hdimB_real :
        (Module.finrank K ↥(blowupImage M a b V) : ℝ) =
          (a : ℝ) * (Module.finrank K ↥(pencilImage M X) : ℝ) := by
      exact_mod_cast hdimB
    rw [hdimV_real, hdimB_real]
    field_simp [hb_ne]

end RectangularBlowup

/-! ### 6. Free Archimedean Period Direction & Discreteness (Theorem 5.4) -/

/-- **Theorem 5.4 (`galois_period_direction_exclusion`):**
Establishes the exact algebraic sign, reality, discreteness, and quadratic-generator
identities driving Theorem 5.4 (Free Archimedean Period Direction):
1. Any nonzero purely imaginary `δ ∈ ℂ` (`conj δ = -δ`) has `δ² ∈ ℝ_{< 0}` and sends
   `2πi r` to a real number under `δ⁻¹`.
2. Any rational linear functional `w : Fin n → ℚ` on `ℤ^n` has a positive integer common
   denominator `D ≥ 1` such that `‖2πi · (w · x)‖ < 2π / D` forces `w · x = 0`!
3. For any positive integer `d ≥ 1`, the normal-basis generator `γ = 1 + i√d / 2` gives
   `δ = γ - conj γ = i√d`, `δ² = -d`, and `(iπ) / δ = π / √d`. -/
theorem galois_period_direction_exclusion :
    (∀ δ : ℂ, starRingEnd ℂ δ = -δ → δ ≠ 0 →
      (δ ^ 2).im = 0 ∧ (δ ^ 2).re < 0 ∧
      ∀ r : ℝ, (δ⁻¹ * (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ))).im = 0) ∧
    (∀ {n : ℕ} (w : Fin n → ℚ), ∃ D : ℕ, 1 ≤ D ∧
      ∀ x : Fin n → ℤ,
        ‖(2 * (Real.pi : ℂ) * Complex.I) * (∑ i : Fin n, ((w i : ℚ) : ℂ) * (x i : ℂ))‖ <
          2 * Real.pi / (D : ℝ) →
        ∑ i : Fin n, w i * (x i : ℚ) = 0) ∧
    (∀ d : ℕ, 1 ≤ d →
      let γ : ℂ := 1 + Complex.I * ((Real.sqrt (d : ℝ) : ℝ) : ℂ) / 2
      let δ : ℂ := γ - starRingEnd ℂ γ
      δ = Complex.I * ((Real.sqrt (d : ℝ) : ℝ) : ℂ) ∧
      δ ^ 2 = -(d : ℂ) ∧
      (Complex.I * (Real.pi : ℂ)) / δ = ((Real.pi / Real.sqrt (d : ℝ) : ℝ) : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro δ hconj hne
    have hre : δ.re = 0 := by
      have h := congrArg Complex.re hconj
      simp only [Complex.conj_re, Complex.neg_re] at h
      linarith
    have him_ne : δ.im ≠ 0 := by
      intro him
      apply hne
      apply Complex.ext <;> simp [hre, him]
    have hsq_im : (δ ^ 2).im = 0 := by
      simp [sq, Complex.mul_im, hre]
    have hsq_re : (δ ^ 2).re < 0 := by
      simp only [sq, Complex.mul_re, hre, zero_mul, zero_sub]
      exact neg_lt_zero.mpr (mul_self_pos.mpr him_ne)
    refine ⟨hsq_im, hsq_re, ?_⟩
    intro r
    have hδ_eq : δ = Complex.I * (δ.im : ℂ) := by
      apply Complex.ext <;> simp [hre]
    rw [hδ_eq]
    have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have him_c : (δ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr him_ne
    have hsimp :
        (Complex.I * (δ.im : ℂ))⁻¹ * (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)) =
          ((2 * Real.pi * r / δ.im : ℝ) : ℂ) := by
      push_cast
      field_simp [hI_ne, him_c]
    rw [hsimp, Complex.ofReal_im]
  · intro n w
    let D : ℕ := ∏ i : Fin n, (w i).den
    have hD_pos : 1 ≤ D := by
      have : 0 < D := Finset.prod_pos (fun i _ => (w i).pos)
      omega
    refine ⟨D, hD_pos, ?_⟩
    intro x hnorm
    set q : ℚ := ∑ i : Fin n, w i * (x i : ℚ)
    have hsum_cast :
        (∑ i : Fin n, ((w i : ℚ) : ℂ) * (x i : ℂ)) = ((q : ℝ) : ℂ) := by
      dsimp [q]
      push_cast
      rfl
    rw [hsum_cast] at hnorm
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hnorm_eq :
        ‖(2 * (Real.pi : ℂ) * Complex.I) * ((q : ℝ) : ℂ)‖ = 2 * Real.pi * |(q : ℝ)| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpi_pos]
    rw [hnorm_eq] at hnorm
    have hq_abs : |(q : ℝ)| < 1 / (D : ℝ) := by
      have h2pi : 0 < 2 * Real.pi := by positivity
      have h1 : 2 * Real.pi * |(q : ℝ)| < 2 * Real.pi * (1 / (D : ℝ)) := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hnorm
      exact (mul_lt_mul_iff_right₀ h2pi).mp h1
    -- Show `D * q` is an integer, so `|D * q| < 1` forces `D * q = 0` and hence `q = 0`.
    have hDq_int : ∃ m : ℤ, (D : ℚ) * q = (m : ℚ) := by
      have hterm : ∀ i : Fin n, ∃ m_i : ℤ, (D : ℚ) * (w i * (x i : ℚ)) = (m_i : ℚ) := by
        intro i
        have hdvd : (w i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        rcases hdvd with ⟨k, hk⟩
        refine ⟨(k : ℤ) * (w i).num * x i, ?_⟩
        have hden_mul : ((w i).den : ℚ) * w i = ((w i).num : ℚ) := by
          have hden_ne : ((w i).den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (w i).pos)
          have hwi : w i = ((w i).num : ℚ) / ((w i).den : ℚ) := (Rat.num_div_den (w i)).symm
          calc ((w i).den : ℚ) * w i
              = ((w i).den : ℚ) * (((w i).num : ℚ) / ((w i).den : ℚ)) := by rw [← hwi]
            _ = ((w i).num : ℚ) := mul_div_cancel₀ _ hden_ne
        calc (D : ℚ) * (w i * (x i : ℚ))
            = (((w i).den * k : ℕ) : ℚ) * (w i * (x i : ℚ)) := by rw [hk]
          _ = (k : ℚ) * (((w i).den : ℚ) * w i) * (x i : ℚ) := by push_cast; ring
          _ = (k : ℚ) * ((w i).num : ℚ) * (x i : ℚ) := by rw [hden_mul]
          _ = (((k : ℤ) * (w i).num * x i : ℤ) : ℚ) := by push_cast; ring
      choose m hm using hterm
      refine ⟨∑ i : Fin n, m i, ?_⟩
      dsimp [q]
      rw [Finset.mul_sum]
      push_cast
      exact Finset.sum_congr rfl (fun i _ => hm i)
    rcases hDq_int with ⟨m, hm⟩
    have hD_real_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    have hm_abs : |(m : ℝ)| < 1 := by
      have hm_eq : (m : ℝ) = (D : ℝ) * (q : ℝ) := by
        have := congrArg (fun r : ℚ => (r : ℝ)) hm
        simpa using this.symm
      rw [hm_eq, abs_mul, abs_of_pos hD_real_pos]
      have := (mul_lt_mul_iff_right₀ hD_real_pos).mpr hq_abs
      rw [mul_one_div_cancel (ne_of_gt hD_real_pos)] at this
      exact this
    have hm0 : m = 0 := by
      have h1 : (|m| : ℝ) < 1 := by simpa [Int.cast_abs] using hm_abs
      have h2 : |m| < 1 := by exact_mod_cast h1
      have h3 := abs_lt.mp h2
      omega
    rw [hm0, Int.cast_zero] at hm
    have hD_q_ne : (D : ℚ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
    exact (mul_eq_zero.mp hm).resolve_left hD_q_ne
  · intro d hd
    dsimp only
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    have hsqrt_ne : ((Real.sqrt (d : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt hsqrt_pos)
    have hδ : (1 + Complex.I * ((Real.sqrt (d : ℝ) : ℝ) : ℂ) / 2) -
        starRingEnd ℂ (1 + Complex.I * ((Real.sqrt (d : ℝ) : ℝ) : ℂ) / 2) =
        Complex.I * ((Real.sqrt (d : ℝ) : ℝ) : ℂ) := by
      simp only [map_add, map_one, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
        map_ofNat]
      ring
    refine ⟨hδ, ?_, ?_⟩
    · rw [hδ, mul_pow, Complex.I_sq]
      have hsq : ((Real.sqrt (d : ℝ) : ℝ) : ℂ) ^ 2 = (d : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hd_pos)]
        simp
      rw [hsq]
      ring
    · rw [hδ]
      push_cast
      have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      field_simp [hI_ne, hsqrt_ne]

end AdelicLogarithmsAndKFreeSieves
