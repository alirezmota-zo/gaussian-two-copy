import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The half-angle reduction for a pair of real Gaussian copies

The mean of a doubled matrix and its conjugate under independent local
rotations is orthogonally conjugate to two copies of a single cosine twist.
The reduction, including the determinant identity, is purely algebraic.
Positive definiteness selects the positive square root of the ratio.
-/

noncomputable section
namespace GaussianLoops
open Matrix

variable {ι : Type*}

/-- The cosine twist of an interaction matrix by site angles. -/
def twist (K : Matrix ι ι ℝ) (θ : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => K i j * Real.cos ((θ i - θ j) / 2)

/-- Two copies of the same matrix, with no interactions between the copies. -/
def twoCopies (K : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks K 0 0 K

private def cosBlock (K : Matrix ι ι ℝ) (θ : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => K i j * Real.cos (θ i - θ j)

private def sinBlock (K : Matrix ι ι ℝ) (θ : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => K i j * Real.sin (θ i - θ j)

variable [DecidableEq ι]

/-- Rotate the two real coordinates at site i by θ i. -/
def localRotation (θ : ι → ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks (diagonal fun i => Real.cos (θ i)) (-(diagonal fun i => Real.sin (θ i)))
    (diagonal fun i => Real.sin (θ i)) (diagonal fun i => Real.cos (θ i))

variable [Fintype ι]

private theorem rotated_blocks (K : Matrix ι ι ℝ) (θ : ι → ℝ) :
    (localRotation θ)ᵀ * twoCopies K * localRotation θ =
      fromBlocks (cosBlock K θ) (sinBlock K θ) (-(sinBlock K θ)) (cosBlock K θ) := by
  unfold localRotation twoCopies
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [transpose_neg, diagonal_transpose, mul_zero, add_zero, zero_add, neg_mul, mul_neg]
  congr 1 <;> ext i j <;>
    simp [cosBlock, sinBlock, diagonal_mul, mul_diagonal, Real.cos_sub, Real.sin_sub] <;> ring

/-- Local rotations preserve the Euclidean inner product. -/
theorem localRotation_orthogonal (θ : ι → ℝ) :
    (localRotation θ)ᵀ * localRotation θ = 1 := by
  have hc : cosBlock 1 θ = 1 := by
    ext i j
    by_cases h : i = j <;> simp [cosBlock, Matrix.one_apply, h]
  have hs : sinBlock 1 θ = 0 := by
    ext i j
    by_cases h : i = j <;> simp [sinBlock, Matrix.one_apply, h]
  have h := rotated_blocks 1 θ
  rw [hc, hs, neg_zero, fromBlocks_one, twoCopies, fromBlocks_one, Matrix.mul_one] at h
  exact h

/-- The averaged precision matrix after independent rotations. -/
def rotationMean (K : Matrix ι ι ℝ) (θ : ι → ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  (1 / 2 : ℝ) • (twoCopies K + (localRotation θ)ᵀ * twoCopies K * localRotation θ)

private lemma cos_double_half (x : ℝ) : Real.cos x = 2 * Real.cos (x/2)^2 - 1 := by
  simpa only [show 2 * (x / 2) = x by ring] using Real.cos_two_mul (x/2)

private lemma sin_double_half (x : ℝ) : Real.sin x = 2 * Real.sin (x/2) * Real.cos (x/2) := by
  simpa only [show 2 * (x / 2) = x by ring] using Real.sin_two_mul (x/2)

/-- Rotating the basis by half the angles eliminates both off-diagonal blocks. -/
theorem rotation_half_angle (K : Matrix ι ι ℝ) (θ : ι → ℝ) :
    rotationMean K θ =
      (localRotation (fun i => θ i / 2))ᵀ * twoCopies (twist K θ) *
        localRotation (fun i => θ i / 2) := by
  rw [rotationMean, rotated_blocks, rotated_blocks, twoCopies, fromBlocks_add, fromBlocks_smul]
  congr 1 <;> ext i j <;>
    simp only [cosBlock, sinBlock, twist, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul,
      ← sub_div] <;>
    first | rw [cos_double_half (θ i - θ j)] | rw [sin_double_half (θ i - θ j)]
  all_goals ring

theorem twoCopies_det (K : Matrix ι ι ℝ) : (twoCopies K).det = K.det ^ 2 := by
  rw [twoCopies, det_fromBlocks_zero₂₁, sq]

/-- The two-copy determinant is a perfect square for any real matrix. -/
theorem rotationMean_det (K : Matrix ι ι ℝ) (θ : ι → ℝ) :
    (rotationMean K θ).det = (twist K θ).det ^ 2 := by
  have h := congrArg Matrix.det (localRotation_orthogonal fun i => θ i / 2)
  rw [Matrix.det_mul, Matrix.det_one] at h
  rw [rotation_half_angle, Matrix.det_mul, Matrix.det_mul, twoCopies_det,
    mul_right_comm, h, one_mul]

theorem twoCopies_posDef {K : Matrix ι ι ℝ} (hp : K.PosDef) : (twoCopies K).PosDef := by
  let _ : Invertible K := hp.isUnit.invertible
  have hs : (twoCopies K).PosSemidef := by
    simpa [twoCopies] using (hp.fromBlocks₁₁ (0 : Matrix ι ι ℝ) K).mpr
      (by simpa using hp.posSemidef)
  rw [hs.posDef_iff_det_ne_zero, twoCopies_det]
  exact pow_ne_zero _ hp.det_pos.ne'

private lemma rotated_posDef {K : Matrix ι ι ℝ} (hp : K.PosDef) (φ : ι → ℝ) :
    ((localRotation φ)ᵀ * twoCopies K * localRotation φ).PosDef := by
  have hinj : Function.Injective (localRotation φ).mulVec := by
    intro x y h
    have hh := congrArg (localRotation φ)ᵀ.mulVec h
    simpa only [Matrix.mulVec_mulVec, localRotation_orthogonal, Matrix.one_mulVec] using hh
  have h := (twoCopies_posDef hp).conjTranspose_mul_mul_same hinj
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- The twist occurs as a principal submatrix of a rotated positive matrix. -/
theorem twist_posDef {K : Matrix ι ι ℝ} (hp : K.PosDef) (θ : ι → ℝ) :
    (twist K θ).PosDef := by
  let φ : ι → ℝ := fun i => θ i / 2
  have h := rotated_posDef hp φ
  rw [rotated_blocks] at h
  have hc : (cosBlock K φ).PosDef := h.submatrix Sum.inl_injective
  have heq : twist K θ = cosBlock K φ := by
    ext i j
    simp only [cosBlock, twist, φ, ← sub_div]
  exact heq.symm ▸ hc

theorem rotationMean_posDef {K : Matrix ι ι ℝ} (hp : K.PosDef) (θ : ι → ℝ) :
    (rotationMean K θ).PosDef := by
  rw [rotation_half_angle]
  exact rotated_posDef (twist_posDef hp θ) _

/-- The positive square root of the doubled determinant ratio is a single ratio. -/
theorem rotation_sqrt_ratio {K : Matrix ι ι ℝ} (hp : K.PosDef) (θ : ι → ℝ) :
    Real.sqrt ((twoCopies K).det / (rotationMean K θ).det) = K.det / (twist K θ).det := by
  rw [twoCopies_det, rotationMean_det, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq hp.det_pos.le, Real.sqrt_sq (twist_posDef hp θ).det_pos.le]

end GaussianLoops
end

#print axioms GaussianLoops.rotation_half_angle
#print axioms GaussianLoops.rotationMean_det
#print axioms GaussianLoops.twist_posDef
#print axioms GaussianLoops.rotationMean_posDef
#print axioms GaussianLoops.rotation_sqrt_ratio
