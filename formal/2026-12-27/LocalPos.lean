import MaxDefs

/-!
# Small symmetric perturbations

Conjugation by an inverse square factor reduces the base point to the
identity. In the eigenbasis of the direction a finite list of scalar
inequalities suffices, including when the index set is empty.
-/

namespace GaussianLoops
open Matrix MatrixOrder Filter Topology Unitary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K D : Matrix ι ι ℝ}

private theorem eventually_posDef_one_add_smul (h : D.IsHermitian) :
    ∀ᶠ t : ℝ in 𝓝 0, (1 + t • D).PosDef := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < 1 + t * h.eigenvalues i := by
    apply eventually_all.mpr
    intro i
    exact continuousAt_const.eventually_lt
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) (by simp)
  have hd : D = conjStarAlgAut ℝ _ h.eigenvectorUnitary (diagonal h.eigenvalues) := by
    simpa using h.spectral_theorem
  filter_upwards [he] with t ht
  have hd' : 1 + t • D = conjStarAlgAut ℝ _ h.eigenvectorUnitary
      (diagonal fun i => 1 + t * h.eigenvalues i) := by
    rw [← diagonal_add, diagonal_one]
    change _ = conjStarAlgAut ℝ _ h.eigenvectorUnitary (1 + diagonal (t • h.eigenvalues))
    rw [diagonal_smul, map_add, map_one, map_smul, ← hd]
  rw [hd', conjStarAlgAut_apply, isUnit_coe.posDef_star_right_conjugate_iff,
    posDef_diagonal_iff]
  exact ht

/-- Positive definiteness holds on a neighborhood of zero on every
symmetric affine line through a positive definite real matrix. -/
theorem eventually_posDef_add_smul (hp : K.PosDef) (hd : D.IsSymm) :
    ∀ᶠ t : ℝ in 𝓝 0, (K + t • D).PosDef := by
  obtain ⟨B, hB, hK⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hp.isStrictlyPositive
  have hi : B * B⁻¹ = 1 := mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hB)
  have hbase : star B⁻¹ * K * B⁻¹ = 1 := by
    rw [hK, ← Matrix.mul_assoc, ← star_mul, hi, star_one, one_mul, hi]
  have hD : (star B⁻¹ * D * B⁻¹).IsHermitian :=
    isHermitian_conjTranspose_mul_mul _ (isHermitian_iff_isSymm.mpr hd)
  filter_upwards [eventually_posDef_one_add_smul hD] with t ht
  rw [← (isUnit_nonsing_inv_iff.mpr hB).posDef_star_left_conjugate_iff,
    Matrix.mul_add, Matrix.add_mul, hbase, Matrix.mul_smul, Matrix.smul_mul]
  exact ht

end GaussianLoops

#print axioms GaussianLoops.eventually_posDef_add_smul
