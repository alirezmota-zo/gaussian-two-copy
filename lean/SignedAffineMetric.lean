import Mathlib
namespace SignedFiber
/-- Trace symmetric inverse divergence controls the exact squared
logarithmic eigenvalue displacement with sharp unit coefficient. -/
theorem log_sq_le_sym_inverse (z : ℝ) (hz : 0<z) :
    (Real.log z)^2 ≤ z+z⁻¹-2 := by
  let t := Real.log z/2
  have hs : t^2 ≤ (Real.sinh t)^2 := by
    rcases le_or_gt 0 t with h|h
    · have hs := (Real.self_le_sinh_iff).2 h
      exact pow_le_pow_left₀ h hs 2
    · have hs := (Real.sinh_le_self_iff).2 h.le
      have hsn : 0 ≤ -t := by linarith
      have hneg : -t ≤ -Real.sinh t := by linarith
      nlinarith [pow_le_pow_left₀ hsn hneg 2]
  have hp : Real.exp t*Real.exp t=z := by
    rw [← Real.exp_add,show t+t=Real.log z by dsimp [t]; ring,Real.exp_log hz]
  have hn : Real.exp (-t)*Real.exp (-t)=z⁻¹ := by
    rw [← Real.exp_add,show -t + -t= -Real.log z by dsimp [t]; ring,Real.exp_neg,Real.exp_log hz]
  have hm : Real.exp t*Real.exp (-t)=1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [Real.sinh_eq] at hs
  change (Real.log z/2)^2 ≤ _ at hs
  nlinarith [hs,hp,hn,hm]

/-- Finite spectral assembly: if the trace symmetric inverse divergence
is bounded by the edge square-root sum, the affine metric follows. The
actual trace/eigenvalue matrix identification is a separate lemma. -/
theorem affine_metric_squared_bound {I E : Type*} [Fintype I] [Fintype E]
    (l : I → ℝ) (W U : E → ℝ) (hl : ∀ i, 0<l i)
    (htrace : (∑ i, (l i+(l i)⁻¹-2)) ≤ 2*∑ e,(Real.sqrt (W e)-Real.sqrt (U e))^2) :
    (∑ i, (Real.log (l i))^2) ≤ 2*∑ e,(Real.sqrt (W e)-Real.sqrt (U e))^2 := by
  exact (Finset.sum_le_sum fun i _ => log_sq_le_sym_inverse (l i) (hl i)).trans htrace

#print axioms log_sq_le_sym_inverse
#print axioms affine_metric_squared_bound
end SignedFiber
