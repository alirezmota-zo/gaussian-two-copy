import Marginals

/-!
# Local rotations of two Gaussian copies

For centered independent copies, the product of two local rotation
generators expands into four products of single-copy moments. We start
with that expansion and the prescribed position and momentum moments in
units with ℏ = 1. No commutation of position with momentum on the same
site is used in the calculation. The physical operator interpretation
and the single-copy moment formulas are external inputs.

The resulting covariance matrix is half the graph Laplacian of the
interaction. This identity holds without a sign condition on K.
-/

noncomputable section
namespace GaussianLoops
open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}

/-- The factorized expansion of ⟨Lᵢ Lⱼ⟩, where
Lᵢ = xᵢ⁽¹⁾ pᵢ⁽²⁾ − pᵢ⁽¹⁾ xᵢ⁽²⁾. The order of the two mixed moments matters. -/
def chargeMoment (K : Matrix ι ι ℝ) : Matrix ι ι ℂ := fun i j =>
  let xx : ℂ := (K⁻¹ i j : ℂ) / 2
  let pp : ℂ := (K i j : ℂ) / 2
  let δ : ℂ := if i = j then 1 else 0
  let xp := Complex.I * δ / 2
  let px := -Complex.I * δ / 2
  xx * pp - xp * px - px * xp + pp * xx

/-- The local generators have zero mean, so the real second moment is
the covariance. -/
def chargeCov (K : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => (chargeMoment K i j).re

/-- The complex contraction is already real, including on the diagonal. -/
theorem charge_moment_eq (K : Matrix ι ι ℝ) (i j : ι) :
    chargeMoment K i j =
      (((K⁻¹ i j * K i j - (if i = j then 1 else 0)) / 2 : ℝ) : ℂ) := by
  unfold chargeMoment
  dsimp only
  by_cases h : i = j <;> simp only [h, ite_true, ite_false] <;> push_cast <;> ring_nf
  rw [Complex.I_sq]
  ring

theorem charge_cov_eq (K : Matrix ι ι ℝ) (i j : ι) :
    chargeCov K i j = (K⁻¹ i j * K i j - (if i = j then 1 else 0)) / 2 := by
  rw [chargeCov, charge_moment_eq, Complex.ofReal_re]

/-- The cross-covariance recovers a single edge weight. -/
theorem charge_cov_offdiag (K : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) :
    chargeCov K i j = -interaction K i j / 2 := by
  rw [charge_cov_eq, interaction, ite_eq_right hij, ite_eq_right hij]
  ring

/-- Matching the off-diagonal covariances alone fixes the interaction. -/
theorem interaction_eq_of_charge_cov {L : Matrix ι ι ℝ}
    (h : ∀ i j, i ≠ j → chargeCov K i j = chargeCov L i j) :
    interaction K = interaction L := by
  ext i j
  by_cases hij : i = j
  · simp [interaction, hij]
  have he := h i j hij
  rw [charge_cov_offdiag K hij, charge_cov_offdiag L hij] at he
  linarith

/-- The full rotation has zero covariance with every local rotation. -/
theorem charge_cov_row (hk : K.PosDef) (i : ι) : ∑ j, chargeCov K i j = 0 := by
  have h : ∑ j, K⁻¹ i j * K j i = 1 := by
    change (K⁻¹ * K) i i = 1
    rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hk.det_pos.ne'), one_apply_eq]
  have hs (j : ι) : K j i = K i j := by simpa using hk.isHermitian.apply i j
  simp_rw [hs] at h
  simp only [charge_cov_eq, ← Finset.sum_div, Finset.sum_sub_distrib, h]
  simp

theorem charge_cov_diag (hk : K.PosDef) (i : ι) :
    chargeCov K i i = (∑ j, interaction K i j) / 2 := by
  have h : ∑ j, (2 * chargeCov K i j + interaction K i j) = 2 * chargeCov K i i := by
    rw [Finset.sum_eq_single i]
    · simp [interaction]
    · intro j _ hji
      rw [charge_cov_offdiag K (Ne.symm hji)]
      ring
    · simp
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, charge_cov_row hk i] at h
  linarith

/-- Doubled covariance equals the Laplacian of the interaction matrix. -/
theorem charge_cov_laplacian (hk : K.PosDef) :
    (2 : ℝ) • chargeCov K =
      diagonal (fun i => ∑ j, interaction K i j) - interaction K := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  by_cases hij : i = j
  · subst j
    rw [charge_cov_diag hk, diagonal_apply_eq, show interaction K i i = 0 by simp [interaction]]
    ring
  · rw [charge_cov_offdiag K hij, diagonal_apply_ne _ hij]
    ring

/-- Twice the variance of the sum of local generators over a cut equals
the sum of its excess squared normal modes. -/
theorem charge_variance_eq_excess (hk : K.PosDef) (A : Finset ι) :
    2 * (∑ i ∈ A, ∑ j ∈ A, chargeCov K i j) = excess K A := by
  rw [excess_cut hk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : (∑ j ∈ A, chargeCov K i j) + (∑ j ∈ Aᶜ, chargeCov K i j) = 0 := by
    rw [sum_add_sum_compl, charge_cov_row hk i]
  rw [eq_neg_of_add_eq_zero_left h, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hij : i ≠ j := fun h => mem_compl.mp hj (h ▸ hi)
  rw [charge_cov_offdiag K hij]
  ring

end GaussianLoops
end

#print axioms GaussianLoops.charge_moment_eq
#print axioms GaussianLoops.interaction_eq_of_charge_cov
#print axioms GaussianLoops.charge_cov_laplacian
#print axioms GaussianLoops.charge_variance_eq_excess
