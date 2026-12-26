import ChargeMeasurement
import Rigidity
import Existence

/-! # Gaussian fidelity and finite-data stability under symmetric errors -/
set_option autoImplicit false
noncomputable section
namespace GaussianLoops
open Matrix MatrixOrder MeasureTheory
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K L : Matrix ι ι ℝ}

/-- Squared normalized inner product in position coordinates. -/
def positionFidelity (K L : Matrix ι ι ℝ) : ℝ :=
  (∫ x, envelope K x * envelope L x)^2 /
    ((∫ x, envelope K x ^ 2) * ∫ x, envelope L x ^ 2)

theorem position_eq (hk : K.PosDef) (hl : L.PosDef) :
    positionFidelity K L = fidelity K L := by
  let A := (1/2 : ℝ) • (K+L)
  have ha : A.PosDef := (hk.add hl).smul (by norm_num : (0:ℝ) < 1/2)
  have hv : (∫ x, envelope K x * envelope L x) = ∫ x, envelope A x ^ 2 := by
    apply integral_congr_ae
    filter_upwards with x
    simp only [envelope, sq, ← Real.exp_add, A, smul_mulVec, add_mulVec,
      dotProduct_smul, dotProduct_add, smul_eq_mul]
    congr 1
    ring
  have hp := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have ha' := Real.sqrt_ne_zero'.mpr ha.det_pos
  have hk' := Real.sqrt_ne_zero'.mpr hk.det_pos
  have hl' := Real.sqrt_ne_zero'.mpr hl.det_pos
  unfold positionFidelity fidelity
  rw [hv, wave_norm hk, wave_norm hl, wave_norm ha, Real.sqrt_mul hk.det_pos.le,
    div_pow, Real.sq_sqrt ha.det_pos.le]
  change _ = _ / A.det
  field_simp

theorem position_stability (hk : Canonical K) (hl : Canonical L) :
    Real.exp (-(rootDistanceSq (interaction K) (interaction L)) / 8) ≤ positionFidelity K L := by
  rw [position_eq hk.pd hl.pd, ← observed_eq_interaction hk.pd, ← observed_eq_interaction hl.pd]
  exact fidelity_from_moments hk hl

theorem root_sq_error {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b)^2 ≤ |a-b| := by
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg a)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg b)]

def graphEstimate (C : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => if i = j then 0 else max 0 (-2 * C i j)

/-- The errors are counted on ordered pairs, excluding the diagonal when εᵢᵢ = 0. -/
theorem estimated_fidelity (hk : Canonical K) (C ε : Matrix ι ι ℝ) (hs : C.IsSymm)
    (hd : ∀ i, ε i i = 0)
    (he : ∀ i j, i ≠ j → |C i j - (-(interaction K i j) / 2)| ≤ ε i j) :
    ∃ L : Matrix ι ι ℝ, Canonical L ∧ interaction L = graphEstimate C ∧
      Real.exp (-(∑ i, ∑ j, ε i j) / 4) ≤ positionFidelity K L := by
  have hv : (graphEstimate C).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, graphEstimate, hs.apply j i, eq_comm]
  have hn : ∀ i j, 0 ≤ graphEstimate C i j := by
    intro i j
    unfold graphEstimate
    split
    · exact le_rfl
    · exact le_max_left _ _
  obtain ⟨L, hp, hdiag, hoff, hg⟩ := exists_interaction hv hn (by simp [graphEstimate])
  have hl : Canonical L := ⟨hp,hdiag,hoff⟩
  refine ⟨L, hl, hg, le_trans ?_ (position_stability hk hl)⟩
  apply Real.exp_le_exp.mpr
  have h : rootDistanceSq (interaction K) (interaction L) ≤ 2 * (∑ i, ∑ j, ε i j) := by
    rw [hg, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hw := hk.links_nonneg i j
    apply (root_sq_error hw (hn i j)).trans
    by_cases h : i = j
    · subst j
      simp [interaction, graphEstimate, hd]
    · have hh := abs_le.mp (he i j h)
      simp only [graphEstimate, ite_eq_right h]
      rw [abs_le]
      rcases le_total 0 (-2 * C i j) with ha|ha
      · rw [max_eq_right ha]
        constructor <;> linarith
      · rw [max_eq_left ha]
        constructor <;> linarith
  linarith

#print axioms position_eq
#print axioms position_stability
#print axioms root_sq_error
#print axioms estimated_fidelity
end GaussianLoops
