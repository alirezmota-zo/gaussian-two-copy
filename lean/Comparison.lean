import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix comparison for the Gaussian overlap
The proofs in this file permit arbitrary real positive definite matrices.
-/

noncomputable section
namespace GaussianLoops
open Matrix MatrixOrder Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K L : Matrix ι ι ℝ}

def discrepancy (K L : Matrix ι ι ℝ) : ℝ :=
  ((K - L) * (L⁻¹ - K⁻¹)).trace

/-- Squared overlap, in determinant form. -/
def fidelity (K L : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt (K.det * L.det) / ((1/2 : ℝ) • (K + L)).det

private theorem inv_mul_self_pd (h : K.PosDef) : K⁻¹ * K = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne')

private theorem mul_inv_self_pd (h : K.PosDef) : K * K⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_pos.ne')

/-- A vanishing or negative discrepancy forces the two matrices to coincide. -/
theorem eq_of_discrepancy_le (hk : K.PosDef) (hl : L.PosDef)
    (hle : discrepancy K L ≤ 0) : K = L := by
  let D := K - L
  have hd : D.IsHermitian := hk.isHermitian.sub hl.isHermitian
  have he : L⁻¹ - K⁻¹ = L⁻¹ * D * K⁻¹ := by
    rw [show D = K - L by rfl, Matrix.mul_sub, inv_mul_self_pd hl,
        Matrix.sub_mul, Matrix.mul_assoc, mul_inv_self_pd hk, Matrix.mul_one, Matrix.one_mul]
  obtain ⟨B, hB, hb⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hk.inv.isStrictlyPositive
  have hp := (hl.inv.posSemidef.conjTranspose_mul_mul_same D).mul_mul_conjTranspose_same B
  rw [hd.eq] at hp
  have ht : (B * (D * L⁻¹ * D) * Bᴴ).trace = discrepancy K L := by
    unfold discrepancy
    rw [he, hb, star_eq_conjTranspose, trace_mul_cycle]
    change (Bᴴ * B * (D * L⁻¹ * D)).trace = (D * (L⁻¹ * D * (Bᴴ * B))).trace
    rw [trace_mul_comm (Bᴴ * B)]
    simp only [Matrix.mul_assoc]
  have h0 := hp.trace_eq_zero_iff.mp (le_antisymm (ht ▸ hle) hp.trace_nonneg)
  have h1 : D * L⁻¹ * D = 0 := by
    apply hB.mul_left_cancel
    apply (show IsUnit Bᴴ from hB.star).mul_right_cancel
    simpa using h0
  obtain ⟨A, hA, ha⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hl.inv.isStrictlyPositive
  apply sub_eq_zero.mp
  apply hA.mul_left_cancel
  rw [Matrix.mul_zero]
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  change (A * D)ᴴ * (A * D) = 0
  rw [ha, star_eq_conjTranspose] at h1
  rw [conjTranspose_mul, hd.eq]
  simpa only [Matrix.mul_assoc] using h1

private lemma logdet_le_trace (hk : K.PosDef) :
    Real.log K.det ≤ K.trace - Fintype.card ι := by
  have he := hk.isHermitian
  rw [he.det_eq_prod_eigenvalues, he.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod (fun i _ => (hk.eigenvalues_pos i).ne')]
  simpa [sum_sub_distrib] using sum_le_sum (s := Finset.univ)
    (fun i _ => Real.log_le_sub_one_of_pos (hk.eigenvalues_pos i))

private lemma logdet_product_le (hk : K.PosDef) (hl : L.PosDef) :
    Real.log (K * L).det ≤ (K * L).trace - Fintype.card ι := by
  obtain ⟨B, hB, hb⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hk.isStrictlyPositive
  have hpos : (B * L * star B).PosDef := hB.posDef_star_right_conjugate_iff.mpr hl
  have h := logdet_le_trace hpos
  rw [trace_mul_cycle, ← hb, det_mul_comm, ← Matrix.mul_assoc, ← hb] at h
  exact h

/-- The natural logarithm of the inverse squared overlap is bounded by J/8. -/
theorem log_fidelity_le (hk : K.PosDef) (hl : L.PosDef) :
    -Real.log (fidelity K L) ≤ discrepancy K L / 8 := by
  let C := (1/2 : ℝ) • (K + L)
  let M := (1/2 : ℝ) • (K⁻¹ + L⁻¹)
  have hc : C.PosDef := (hk.add hl).smul (by norm_num : (0:ℝ) < 1/2)
  have hm : M.PosDef := (hk.inv.add hl.inv).smul (by norm_num : (0:ℝ) < 1/2)
  have he : M = K⁻¹ * C * L⁻¹ := by
    dsimp only [M, C]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, inv_mul_self_pd hk,
        Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, mul_inv_self_pd hl,
        Matrix.mul_one, add_comm L⁻¹]
  have hd : (C * M).det = C.det * (K.det⁻¹ * C.det * L.det⁻¹) := by
    rw [he, det_mul, det_mul, det_mul, det_nonsing_inv, det_nonsing_inv]
    simp
  have ht : (C * M).trace - Fintype.card ι = discrepancy K L / 4 := by
    dsimp only [C, M, discrepancy]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
       Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
       mul_inv_self_pd hk, mul_inv_self_pd hl]
    simp only [trace_smul, trace_add, trace_sub, trace_one, smul_eq_mul]
    ring
  have h := logdet_product_le hc hm
  rw [hd, ht, Real.log_mul hc.det_pos.ne' (by
       exact (mul_pos (mul_pos (inv_pos.mpr hk.det_pos) hc.det_pos)
          (inv_pos.mpr hl.det_pos)).ne'),
       Real.log_mul (mul_pos (inv_pos.mpr hk.det_pos) hc.det_pos).ne'
          (inv_pos.mpr hl.det_pos).ne',
       Real.log_mul (inv_pos.mpr hk.det_pos).ne' hc.det_pos.ne',
       Real.log_inv, Real.log_inv] at h
  change -Real.log (Real.sqrt (K.det * L.det) / C.det) ≤ _
  rw [Real.log_div (Real.sqrt_pos.mpr (mul_pos hk.det_pos hl.det_pos)).ne' hc.det_pos.ne',
      Real.log_sqrt (mul_pos hk.det_pos hl.det_pos).le, Real.log_mul hk.det_pos.ne' hl.det_pos.ne']
  linarith

end GaussianLoops

#print axioms GaussianLoops.eq_of_discrepancy_le
#print axioms GaussianLoops.log_fidelity_le
