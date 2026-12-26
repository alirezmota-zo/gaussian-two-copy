import ChargeMeasurement

/-! Nonzero total charge has zero Born probability in a joint charge basis. -/
set_option autoImplicit false
noncomputable section
namespace GaussianLoops
open Matrix
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem common_twist (K : Matrix ι ι ℝ) (a : ℝ) :
    twist K (fun _ => a) = K := by
  ext i j
  simp [twist]

theorem total_charge {b : HilbertBasis κ ℂ (WaveSpace (ι ⊕ ι))}
    {q : κ → ι → ℤ} (hb : ChargeBasis b q) {K : Matrix ι ι ℝ} (hk : K.PosDef)
    (j : κ) (hj : ∑ i, q j i ≠ 0) :
    outcomeMass b (twoCopies_posDef hk) j = 0 := by
  let a := Real.pi / (∑ i, (q j i : ℝ))
  let p := outcomeMass b (twoCopies_posDef hk)
  have hm := measurement_to_det hb hk (fun _ => a)
  rw [common_twist, div_self hk.det_pos.ne', Complex.ofReal_one] at hm
  have hs : HasSum (fun z => p z - p z * Real.cos (∑ i, a * (q z i : ℝ))) 0 := by
    have hh := (outcomeMass_sum b (twoCopies_posDef hk)).sub (Complex.hasSum_re hm)
    simpa only [phase, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re, Complex.one_re, sub_self, p] using hh
  have hn : ∀ z, 0 ≤ p z - p z * Real.cos (∑ i, a * (q z i : ℝ)) := by
    intro z
    exact sub_nonneg.mpr (mul_le_of_le_one_right (outcomeMass_nonneg _ _ _) (Real.cos_le_one _))
  have he := (hs.summable.le_tsum j (fun i _ => hn i)).trans_eq hs.tsum_eq
  have hz : ∑ i, (q j i : ℝ) ≠ 0 := by exact_mod_cast hj
  rw [← Finset.mul_sum, show a * ∑ i, (q j i : ℝ) = Real.pi from div_mul_cancel₀ _ hz,
    Real.cos_pi] at he
  change p j = 0
  linarith [show 0 ≤ p j from outcomeMass_nonneg _ _ _]

#print axioms common_twist
#print axioms total_charge
end GaussianLoops
