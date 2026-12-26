import OpticalOverlap
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The characteristic function of a projective measurement in a joint
rotation eigenbasis. The eigenbasis is an explicit input. -/
noncomputable section
namespace GaussianLoops
open MeasureTheory Matrix
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev WaveSpace (ι : Type*) [Fintype ι] := Lp ℂ 2 (volume : Measure (ι → ℝ))

theorem envelope_sq_pos {A : Matrix ι ι ℝ} (ha : A.PosDef) :
    0 < ∫ x, envelope A x ^ 2 := by
  rw [wave_norm ha]
  exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _) (Real.sqrt_pos.mpr ha.det_pos)

theorem wave_integrable {A : Matrix ι ι ℝ} (ha : A.PosDef) :
    MemLp (fun x => (envelope A x : ℂ)) 2 volume := by
  have h : Continuous (fun x => (envelope A x : ℂ)) := by
    unfold envelope dotProduct mulVec
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  by_contra hn
  exact (envelope_sq_pos ha).ne' (integral_undef hn)

def wave {A : Matrix ι ι ℝ} (ha : A.PosDef) : WaveSpace ι :=
  (wave_integrable ha).toLp _

theorem rotation_volume (θ : ι → ℝ) :
    MeasurePreserving (Matrix.toLin' (localRotation θ)) volume volume := by
  have h := congrArg Matrix.det (localRotation_orthogonal θ)
  rw [det_mul, det_transpose, det_one] at h
  have hn : (localRotation θ).det ≠ 0 := by intro hz; rw [hz, zero_mul] at h; exact zero_ne_one h
  refine ⟨(Matrix.toLin' (localRotation θ)).continuous_of_finiteDimensional.measurable, ?_⟩
  have habs : |(localRotation θ).det| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, sq, h, Real.sqrt_one]
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hn, abs_inv, habs, inv_one,
    ENNReal.ofReal_one, one_smul]

def pullRotate (θ : ι → ℝ) : WaveSpace (ι ⊕ ι) →ₗᵢ[ℂ] WaveSpace (ι ⊕ ι) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (rotation_volume θ)

theorem wave_inner {A : Matrix ι ι ℝ} (ha : A.PosDef) :
    inner ℂ (wave ha) (wave ha) = ↑(∫ x, envelope A x ^ 2) := by
  rw [L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [(wave_integrable ha).coeFn_toLp] with x hx
  unfold wave
  rw [hx, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_pow, sq]

theorem rotated_inner {K : Matrix ι ι ℝ} (hk : K.PosDef) (θ : ι → ℝ) :
    let w := wave (twoCopies_posDef hk)
    inner ℂ w (pullRotate θ w) = ↑(∫ x, envelope (twoCopies K) x *
      envelope (twoCopies K) (localRotation θ *ᵥ x)) := by
  dsimp only
  rw [L2.inner_def, ← integral_complex_ofReal]
  have hw := (wave_integrable (twoCopies_posDef hk)).coeFn_toLp
  have hc := (rotation_volume θ).quasiMeasurePreserving.ae_eq_comp hw
  have hp := Lp.coeFn_compMeasurePreserving (wave (twoCopies_posDef hk)) (rotation_volume θ)
  apply integral_congr_ae
  filter_upwards [hw, hp.trans hc] with x hx hy
  change inner ℂ (wave (twoCopies_posDef hk) x)
    (Lp.compMeasurePreserving _ (rotation_volume θ) (wave (twoCopies_posDef hk)) x) = _
  rw [hy]
  unfold wave
  rw [hx, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  rfl

variable {κ : Type*}

def phase (q : ι → ℤ) (θ : ι → ℝ) : ℂ :=
  Complex.exp (↑(∑ i, θ i * (q i : ℝ)) * Complex.I)

def outcomeMass (b : HilbertBasis κ ℂ (WaveSpace ι)) {A : Matrix ι ι ℝ}
    (ha : A.PosDef) (j : κ) : ℝ :=
  ‖inner ℂ (b j) (wave ha)‖ ^ 2 / (∫ x, envelope A x ^ 2)

theorem outcomeMass_nonneg (b : HilbertBasis κ ℂ (WaveSpace ι))
    {A : Matrix ι ι ℝ} (ha : A.PosDef) (j : κ) : 0 ≤ outcomeMass b ha j :=
  div_nonneg (sq_nonneg _) (envelope_sq_pos ha).le

theorem outcomeMass_sum (b : HilbertBasis κ ℂ (WaveSpace ι))
    {A : Matrix ι ι ℝ} (ha : A.PosDef) : HasSum (outcomeMass b ha) 1 := by
  have hs := (b.hasSum_inner_mul_inner (wave ha) (wave ha)).div_const
    (↑(∫ x, envelope A x ^ 2) : ℂ)
  have hn := Complex.ofReal_ne_zero.mpr (envelope_sq_pos ha).ne'
  rw [wave_inner, div_self hn] at hs
  apply Complex.hasSum_ofReal.mp
  rw [Complex.ofReal_one]
  convert! hs using 1
  funext j
  dsimp only [outcomeMass]
  rw [Complex.ofReal_div, ← inner_conj_symm (wave ha) (b j), mul_comm,
    Complex.mul_conj, Complex.sq_norm]

/-- The sole spectral input states how the basis vectors transform.
It does not constrain the Gaussian coefficients or assert the count law. -/
def ChargeBasis (b : HilbertBasis κ ℂ (WaveSpace (ι ⊕ ι))) (q : κ → ι → ℤ) : Prop :=
  ∀ θ j, pullRotate θ (b j) = phase (q j) θ • b j

theorem measurement_to_overlap {b : HilbertBasis κ ℂ (WaveSpace (ι ⊕ ι))}
    {q : κ → ι → ℤ} (hb : ChargeBasis b q) {K : Matrix ι ι ℝ} (hk : K.PosDef)
    (θ : ι → ℝ) :
    HasSum (fun j => ↑(outcomeMass b (twoCopies_posDef hk) j) * phase (q j) θ)
      (opticalOverlap K θ : ℂ) := by
  let w := wave (twoCopies_posDef hk)
  let U := pullRotate θ
  have hs := (((b.hasSum_repr w).mapL U.toContinuousLinearMap).mapL (innerSL ℂ w)).div_const
    (↑(∫ x, envelope (twoCopies K) x ^ 2) : ℂ)
  rw [innerSL_apply_apply] at hs
  change HasSum _ (inner ℂ w (pullRotate θ w) / _) at hs
  rw [rotated_inner hk θ] at hs
  rw [opticalOverlap, Complex.ofReal_div]
  convert! hs using 1
  funext j
  rw [innerSL_apply_apply, LinearIsometry.coe_toContinuousLinearMap, map_smul,
    b.repr_apply_apply, inner_smul_right]
  dsimp only [U, outcomeMass, w]
  rw [hb θ j, inner_smul_right, ← inner_conj_symm (wave _) (b j), Complex.ofReal_div,
    Complex.sq_norm, ← Complex.mul_conj]
  ring

theorem measurement_to_det {b : HilbertBasis κ ℂ (WaveSpace (ι ⊕ ι))}
    {q : κ → ι → ℤ} (hb : ChargeBasis b q) {K : Matrix ι ι ℝ} (hk : K.PosDef)
    (θ : ι → ℝ) :
    HasSum (fun j => ↑(outcomeMass b (twoCopies_posDef hk) j) * phase (q j) θ)
      ((K.det / (twist K θ).det : ℝ) : ℂ) :=
  opticalOverlap_eq_det hk θ ▸ measurement_to_overlap hb hk θ

theorem modes_from_count_reuse {b : HilbertBasis κ ℂ (WaveSpace (ι ⊕ ι))}
    {q : κ → ι → ℤ} (hb : ChargeBasis b q) {K L : Matrix ι ι ℝ}
    (hk : K.PosDef) (hl : L.PosDef) (A : Finset ι)
    (hs : ∀ i : Fin (A.card + 1),
      let θ := fun j => if j ∈ A then probeAngle (-(i.val : ℝ)) else 0
      (∑' j, ↑(outcomeMass b (twoCopies_posDef hk) j) * phase (q j) θ) =
      (∑' j, ↑(outcomeMass b (twoCopies_posDef hl) j) * phase (q j) θ)) :
    modes K A = modes L A := by
  apply modes_from_overlaps hk hl A
  intro i
  have h := hs i
  dsimp only at h
  rw [(measurement_to_overlap hb hk _).tsum_eq, (measurement_to_overlap hb hl _).tsum_eq] at h
  exact Complex.ofReal_injective h

end GaussianLoops
end

#print axioms GaussianLoops.envelope_sq_pos
#print axioms GaussianLoops.wave_integrable
#print axioms GaussianLoops.rotation_volume
#print axioms GaussianLoops.wave_inner
#print axioms GaussianLoops.rotated_inner
#print axioms GaussianLoops.outcomeMass_nonneg
#print axioms GaussianLoops.outcomeMass_sum
#print axioms GaussianLoops.measurement_to_overlap
#print axioms GaussianLoops.measurement_to_det
#print axioms GaussianLoops.modes_from_count_reuse
