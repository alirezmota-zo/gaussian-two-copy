import Mathlib
namespace SignedFiber
open Matrix
/-- Complementary cross-minor identity for the actual inverse relation
of two-by-two blocks. No invertible cross block is required. -/
theorem actual_cross_inverse_minor (A C D B U V W Z : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsUnit A.det)
    (hinv : fromBlocks A C D B * fromBlocks U V W Z = 1) :
    (fromBlocks A C D B).det * V.det = C.det := by
  let _ := Matrix.invertibleOfIsUnitDet A hA
  have ht : A*V+C*Z=0 := by
    have h := congrArg Matrix.toBlocks₁₂ hinv
    simpa [fromBlocks_multiply, ← fromBlocks_one] using h
  have hb : D*V+B*Z=1 := by
    have h := congrArg Matrix.toBlocks₂₂ hinv
    simpa [fromBlocks_multiply, ← fromBlocks_one] using h
  have hv : V = -(⅟A*C*Z) := by
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => ⅟A*X) ht
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul, Matrix.mul_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  let S := B-D*⅟A*C
  have hs : S*Z=1 := by
    dsimp [S]
    rw [Matrix.sub_mul]
    rw [hv] at hb
    simp only [Matrix.mul_neg, ← Matrix.mul_assoc] at hb
    simpa only [sub_eq_add_neg,add_comm] using hb
  have hd : S.det*Z.det=1 := by
    exact (Matrix.det_mul S Z).symm.trans (by rw [hs,Matrix.det_one])
  have hdet : (fromBlocks A C D B).det=A.det*S.det := Matrix.det_fromBlocks₁₁ A C D B
  have hvdet : V.det = (⅟A).det*C.det*Z.det := by
    rw [hv,Matrix.det_neg,Matrix.det_mul,Matrix.det_mul]
    simp
  have hinvdet : A.det*(⅟A).det=1 := by
    rw [← Matrix.det_mul, mul_invOf_self,Matrix.det_one]
  rw [hdet,hvdet]
  calc
    _ = (A.det*(⅟A).det)*(S.det*Z.det)*C.det := by ring
    _ = _ := by rw [hinvdet,hd]; ring

#print axioms actual_cross_inverse_minor
end SignedFiber
