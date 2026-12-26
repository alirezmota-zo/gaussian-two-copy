import CutTransform
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Position representation of the two-copy overlap
All integrals use product Lebesgue measure. -/

noncomputable section
namespace GaussianLoops
open Matrix MatrixOrder MeasureTheory
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite-dimensional real Gaussian integration, including the empty product. -/
theorem precision_integral {A : Matrix ι ι ℝ} (ha : A.PosDef) :
    (∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ A *ᵥ x))) =
      (Real.sqrt Real.pi) ^ Fintype.card ι / Real.sqrt A.det := by
  obtain ⟨S, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.posSemidef.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hs
  have hd : A.det = S.det ^ 2 := by rw [hs, det_mul, det_transpose, sq]
  have hn : S.det ≠ 0 := by
    intro he
    have := ha.det_pos
    rw [hd, he] at this
    norm_num at this
  let g : ℝ → ℝ := fun u => Real.exp (-1 * u ^ 2)
  let f : (ι → ℝ) → ℝ := fun y => ∏ i, g (y i)
  have hf : Continuous f := by unfold f g; fun_prop
  have hi : (∫ y, f y) = (Real.sqrt Real.pi) ^ Fintype.card ι := by
    change (∫ y : ι → ℝ, ∏ i, g (y i)) = _
    rw [integral_fintype_prod_volume_eq_pow]
    simp only [g, integral_gaussian, div_one]
  have hx : (fun x : ι → ℝ => Real.exp (-(x ⬝ᵥ A *ᵥ x))) =
      fun x => f (Matrix.toLin' S x) := by
    funext x
    rw [hs, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, toLin'_apply]
    simp only [f, g, dotProduct, ← Real.exp_sum, Finset.sum_neg_distrib,
      neg_mul, one_mul, sq]
  rw [hx, ← integral_map_of_stronglyMeasurable
    (Matrix.toLin' S).continuous_of_finiteDimensional.measurable hf.stronglyMeasurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hn, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), hi, smul_eq_mul, hd, Real.sqrt_sq_eq_abs,
    abs_inv, div_eq_mul_inv, mul_comm]

/-- The position wavefunction before normalizing. -/
def envelope (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  Real.exp (-(x ⬝ᵥ A *ᵥ x) / 2)

/-- The second wavefunction is pulled back by the sitewise rotations.
Dividing by the squared norm normalizes the doubled input. -/
def opticalOverlap (K : Matrix ι ι ℝ) (θ : ι → ℝ) : ℝ :=
  (∫ x, envelope (twoCopies K) x *
    envelope (twoCopies K) (localRotation θ *ᵥ x)) /
  (∫ x, envelope (twoCopies K) x ^ 2)

theorem wave_norm {A : Matrix ι ι ℝ} (ha : A.PosDef) :
    (∫ x, envelope A x ^ 2) =
      (Real.sqrt Real.pi) ^ Fintype.card ι / Real.sqrt A.det := by
  rw [← precision_integral ha]
  apply integral_congr_ae
  filter_upwards with x
  rw [envelope, sq, ← Real.exp_add]
  congr 1
  ring

theorem rotated_wave_product (K : Matrix ι ι ℝ) (θ : ι → ℝ) (x : ι ⊕ ι → ℝ) :
    envelope (twoCopies K) x * envelope (twoCopies K) (localRotation θ *ᵥ x) =
      Real.exp (-(x ⬝ᵥ rotationMean K θ *ᵥ x)) := by
  rw [envelope, envelope, ← Real.exp_add, rotationMean, smul_mulVec, add_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x (localRotation θ)ᵀ, vecMul_transpose]
  congr 1
  ring

theorem opticalOverlap_eq_sqrt {K : Matrix ι ι ℝ} (hk : K.PosDef) (θ : ι → ℝ) :
    opticalOverlap K θ =
      Real.sqrt ((twoCopies K).det / (rotationMean K θ).det) := by
  have hb := twoCopies_posDef hk
  have hm := rotationMean_posDef hk θ
  have hb' := Real.sqrt_ne_zero'.mpr hb.det_pos
  have hm' := Real.sqrt_ne_zero'.mpr hm.det_pos
  have hp := Real.sqrt_ne_zero'.mpr Real.pi_pos
  unfold opticalOverlap
  simp_rw [rotated_wave_product]
  rw [precision_integral hm, wave_norm hb, Real.sqrt_div hb.det_pos.le]
  field_simp

theorem opticalOverlap_eq_det {K : Matrix ι ι ℝ} (hk : K.PosDef) (θ : ι → ℝ) :
    opticalOverlap K θ = K.det / (twist K θ).det :=
  (opticalOverlap_eq_sqrt hk θ).trans (rotation_sqrt_ratio hk θ)

theorem modes_from_overlaps {K L : Matrix ι ι ℝ}
    (hk : K.PosDef) (hl : L.PosDef) (A : Finset ι)
    (hs : ∀ i : Fin (A.card + 1),
      opticalOverlap K (fun j => if j ∈ A then probeAngle (-(i.val : ℝ)) else 0) =
      opticalOverlap L (fun j => if j ∈ A then probeAngle (-(i.val : ℝ)) else 0)) :
    modes K A = modes L A := by
  apply modes_from_angles hk hl A
  intro i
  simpa only [opticalOverlap_eq_sqrt hk, opticalOverlap_eq_sqrt hl, cutSignal] using hs i

end GaussianLoops
end

#print axioms GaussianLoops.precision_integral
#print axioms GaussianLoops.wave_norm
#print axioms GaussianLoops.rotated_wave_product
#print axioms GaussianLoops.opticalOverlap_eq_sqrt
#print axioms GaussianLoops.opticalOverlap_eq_det
#print axioms GaussianLoops.modes_from_overlaps
