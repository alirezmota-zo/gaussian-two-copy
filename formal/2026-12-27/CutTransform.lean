import Marginals
import Rotation
import Mathlib.Tactic.Abel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The single-cut characteristic function

The principal-minor and attenuation calculations are adapted from the
earlier Gaussian cut project. Interpolation recovers every squared mode,
including multiplicities, from a finite set of two-copy rotation overlaps.
-/
noncomputable section
namespace GaussianLoops
open Matrix Finset

def incl {ι : Type*} (A : Finset ι) : ↥A → ι := Subtype.val
lemma incl_injective {ι : Type*} (A : Finset ι) : Function.Injective (incl A) :=
  Subtype.val_injective

/-- Jacobi's complementary minor identity in block form. Keeping only the
first block row of the inverse and filling the second row from the identity
gives an upper triangular block matrix. Multiplication by the original matrix
makes it lower triangular, so both determinants factor. -/
private theorem block_minor {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {M K : Matrix (α ⊕ β) (α ⊕ β) ℝ}
    (h : M * K = 1) : M.toBlocks₁₁.det * K.det = K.toBlocks₂₂.det := by
  rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks K, fromBlocks_multiply,
    ← fromBlocks_one, fromBlocks_inj] at h
  have hb : fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ 0 (1 : Matrix β β ℝ) * K =
      fromBlocks (1 : Matrix α α ℝ) 0 K.toBlocks₂₁ K.toBlocks₂₂ := by
    conv_lhs =>
      rhs
      rw [← fromBlocks_toBlocks K]
    rw [fromBlocks_multiply, h.1, h.2.1]
    simp
  simpa only [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one,
    mul_one, one_mul] using congrArg Matrix.det hb

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}

/-- An inverse principal minor times the full determinant gives the
complementary principal minor. Only nonsingularity is needed. -/
theorem principal_inv_det (hk : K.det ≠ 0) (A : Finset ι) :
    ((K⁻¹).submatrix (incl A) (incl A)).det * K.det =
      (K.submatrix (incl Aᶜ) (incl Aᶜ)).det := by
  let E : ↥A ⊕ ↥(Aᶜ) ≃ ι :=
    (Equiv.sumCongr (Equiv.refl ↥A)
      (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl))).trans (Equiv.sumCompl (· ∈ A))
  have h : (K⁻¹).submatrix E E * K.submatrix E E = 1 := by
    rw [submatrix_mul_equiv, nonsing_inv_mul K (isUnit_iff_ne_zero.mpr hk),
      submatrix_one_equiv]
  have hd := block_minor h
  rw [det_submatrix_equiv_self] at hd
  exact hd


end GaussianLoops
namespace GaussianLoops
open Matrix Finset

/-- Scale precisely the entries joining opposite sides of the cut. -/
def attenuate {ι : Type*} [DecidableEq ι] (A : Finset ι) (c : ℝ) (K : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  fun i j => if (i ∈ A ↔ j ∈ A) then K i j else c * K i j

/-- Keep the first block row of the inverse, scaling its off-diagonal
block by c, and use the second block row of the identity. Multiplying
the attenuated matrix by this triangular matrix cancels the upper right
block without dividing by c. -/
private theorem attenuate_blocks {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {M K : Matrix (α ⊕ β) (α ⊕ β) ℝ}
    (h : M * K = 1) (c : ℝ) :
    M.toBlocks₁₁.det *
      (fromBlocks K.toBlocks₁₁ (c • K.toBlocks₁₂) (c • K.toBlocks₂₁) K.toBlocks₂₂).det =
      (c^2 • (1 : Matrix α α ℝ) + (1-c^2) • (M.toBlocks₁₁ * K.toBlocks₁₁)).det *
        K.toBlocks₂₂.det := by
  rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks K, fromBlocks_multiply,
    ← fromBlocks_one, fromBlocks_inj] at h
  have hb : fromBlocks M.toBlocks₁₁ (c • M.toBlocks₁₂) 0 (1 : Matrix β β ℝ) *
      fromBlocks K.toBlocks₁₁ (c • K.toBlocks₁₂) (c • K.toBlocks₂₁) K.toBlocks₂₂ =
      fromBlocks (c^2 • (1 : Matrix α α ℝ) + (1-c^2) • (M.toBlocks₁₁ * K.toBlocks₁₁))
        0 (c • K.toBlocks₂₁) K.toBlocks₂₂ := by
    rw [fromBlocks_multiply, fromBlocks_inj]
    refine ⟨?_, ?_, by simp, by simp⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two,
        ← h.1, smul_add, sub_smul, one_smul]
      abel
    · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, h.2.1, smul_zero]
  simpa only [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one,
    mul_one] using congrArg Matrix.det hb

/-- Determinant ratio for a cut in a positive definite matrix. -/
theorem attenuate_det {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}
    (hk : K.PosDef) (A : Finset ι) (c : ℝ) :
    (attenuate A c K).det / K.det =
      (c^2 • (1 : Matrix ↥A ↥A ℝ) +
        (1-c^2) • ((K⁻¹).submatrix (incl A) (incl A) * K.submatrix (incl A) (incl A))).det := by
  let E : ↥A ⊕ ↥(Aᶜ) ≃ ι :=
    (Equiv.sumCongr (Equiv.refl ↥A)
      (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl))).trans (Equiv.sumCompl (· ∈ A))
  have h : (K⁻¹).submatrix E E * K.submatrix E E = 1 := by
    rw [submatrix_mul_equiv, nonsing_inv_mul K (isUnit_iff_ne_zero.mpr hk.det_pos.ne'),
      submatrix_one_equiv]
  let B := K.submatrix E E
  have he : (attenuate A c K).submatrix E E =
      fromBlocks B.toBlocks₁₁ (c • B.toBlocks₁₂) (c • B.toBlocks₂₁) B.toBlocks₂₂ := by
    ext i j
    rcases i with (i | i) <;> rcases j with (j | j)
    · change attenuate A c K i.val j.val = K i.val j.val
      simp [attenuate, i.property, j.property]
    · change attenuate A c K i.val j.val = c * K i.val j.val
      simp [attenuate, i.property, Finset.mem_compl.mp j.property]
    · change attenuate A c K i.val j.val = c * K i.val j.val
      simp [attenuate, Finset.mem_compl.mp i.property, j.property]
    · change attenuate A c K i.val j.val = K i.val j.val
      simp [attenuate, Finset.mem_compl.mp i.property, Finset.mem_compl.mp j.property]
  rw [div_eq_iff hk.det_pos.ne']
  apply mul_left_cancel₀ (hk.inv.submatrix (incl_injective A)).det_pos.ne'
  rw [mul_left_comm _ _ K.det, principal_inv_det hk.det_pos.ne',
    ← det_submatrix_equiv_self E (attenuate A c K), he]
  exact attenuate_blocks h c


variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K L : Matrix ι ι ℝ}
/-- Affine changes of a matrix with split characteristic polynomial
act on every root, retaining multiplicities. -/
theorem det_affine_of_splits {M : Matrix ι ι ℝ} (hs : M.charpoly.Splits) (a b : ℝ) :
    (a • (1 : Matrix ι ι ℝ) + b • M).det =
      (M.charpoly.roots.map (fun y => a + b * y)).prod := by
  have hc : M.charpoly.roots.card = Fintype.card ι :=
    hs.natDegree_eq_card_roots.symm.trans (charpoly_natDegree_eq_dim M)
  by_cases hb : b = 0
  · simp [hb, hc, Multiset.prod_replicate]
  let t := a / (-b)
  have ht : -b * t = a := mul_div_cancel₀ a (neg_ne_zero.mpr hb)
  have hmat : a • (1 : Matrix ι ι ℝ) + b • M = (-b) • (Matrix.scalar ι t - M) := by
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_sub, smul_smul, ht,
      neg_smul, sub_neg_eq_add]
  have hf : (fun y : ℝ => a + b * y) = fun y => -b * (t - y) := by
    funext y
    rw [mul_sub, ht, neg_mul, sub_neg_eq_add]
  rw [hmat, det_smul, ← eval_charpoly, hs.eval_eq_prod_roots_of_monic M.charpoly_monic,
    hf, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hc]


/-- The overlap after rotating the two copies on A only. -/
def cutSignal (K : Matrix ι ι ℝ) (A : Finset ι) (t : ℝ) : ℝ :=
  Real.sqrt ((twoCopies K).det / (rotationMean K (fun i => if i ∈ A then t else 0)).det)

theorem cut_signal_inv (hk : K.PosDef) (A : Finset ι) (t : ℝ) :
    (cutSignal K A t)⁻¹ =
      (Real.cos (t/2)^2 • (1 : Matrix ↥A ↥A ℝ) +
       (1 - Real.cos (t/2)^2) • modeMatrix K A).det := by
  have he : twist K (fun i => if i ∈ A then t else 0) = attenuate A (Real.cos (t/2)) K := by
    ext i j
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
      simp [twist, attenuate, hi, hj, neg_div, mul_comm]
  rw [cutSignal, rotation_sqrt_ratio hk, inv_div, he, attenuate_det hk]
  rfl

theorem cut_signal_modes (hk : K.PosDef) (A : Finset ι) (t : ℝ) :
    (cutSignal K A t)⁻¹ =
      ((modes K A).map (fun y => Real.cos (t/2)^2 + (1 - Real.cos (t/2)^2) * y)).prod := by
  rw [cut_signal_inv hk]
  exact det_affine_of_splits (modes_spec hk A).1 _ _

/-- A nonpositive argument x of the characteristic polynomial corresponds to
the real angle 2 arccos sqrt(-x/(1-x)). -/
def probeAngle (x : ℝ) : ℝ := 2 * Real.arccos (Real.sqrt (-x/(1-x)))

theorem cut_signal_eval (hk : K.PosDef) (A : Finset ι) {x : ℝ} (hx : x ≤ 0) :
    (cutSignal K A (probeAngle x))⁻¹ =
      (-(1-x)⁻¹)^A.card * (modeMatrix K A).charpoly.eval x := by
  have h : 0 < 1-x := by linarith
  have hu : 0 ≤ -x/(1-x) := div_nonneg (neg_nonneg.mpr hx) h.le
  have hv : Real.sqrt (-x/(1-x)) ≤ 1 := by
    rw [Real.sqrt_le_iff, div_le_iff₀ h]
    constructor <;> linarith
  have hc : Real.cos (probeAngle x/2)^2 = -x/(1-x) := by
    rw [probeAngle, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
        Real.cos_arccos (by linarith [Real.sqrt_nonneg (-x/(1-x))]) hv, Real.sq_sqrt hu]
  rw [cut_signal_inv hk, hc]
  have he : (-x/(1-x)) • (1 : Matrix ↥A ↥A ℝ) + (1 - -x/(1-x)) • modeMatrix K A =
      (-(1-x)⁻¹) • (Matrix.scalar ↥A x - modeMatrix K A) := by
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_sub, smul_smul,
      neg_smul, neg_mul, neg_smul, sub_neg_eq_add]
    rw [show -x / (1-x) = -((1-x)⁻¹*x) by ring,
        show 1 - -((1-x)⁻¹*x) = (1-x)⁻¹ by field_simp; ring, neg_smul]
  rw [he, det_smul, ← eval_charpoly, Fintype.card_coe]

/-- The points are x = 0, -1, ..., -|A|. No sign hypothesis on the couplings. -/
theorem modes_from_angles (hk : K.PosDef) (hl : L.PosDef) (A : Finset ι)
    (h : ∀ i : Fin (A.card + 1),
        cutSignal K A (probeAngle (-(i.val : ℝ))) =
        cutSignal L A (probeAngle (-(i.val : ℝ)))) :
    modes K A = modes L A := by
  have hc : (modeMatrix K A).charpoly = (modeMatrix L A).charpoly := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
      (f := fun i : Fin (A.card + 1) => -(i.val : ℝ))
    · intro i j hij
      simp only [neg_inj, Nat.cast_inj] at hij
      exact Fin.ext hij
    · intro i
      have hx : -(i.val : ℝ) ≤ 0 := neg_nonpos.mpr (by positivity)
      have he := congrArg Inv.inv (h i)
      rw [cut_signal_eval hk A hx, cut_signal_eval hl A hx] at he
      exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr
        (inv_ne_zero (show 1 - -(i.val : ℝ) ≠ 0 by linarith)))) he
    · simp [charpoly_natDegree_eq_dim]
  unfold modes
  rw [hc]

end GaussianLoops
end

#print axioms GaussianLoops.cut_signal_modes
#print axioms GaussianLoops.modes_from_angles
