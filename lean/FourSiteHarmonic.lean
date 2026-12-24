import Mathlib
namespace SignedFiber
open Matrix Polynomial

/-- Leading matrix of the cleared two-by-two cut determinant:
the lower right block is constant, so the leading cross minor
coefficient does not depend on diagonal blocks. -/
theorem cross_leading_det (a b c d p q r s : ℝ) :
    (Matrix.det (!![p,q,a,b; r,s,c,d; a,c,0,0; b,d,0,0] : Matrix (Fin 4) (Fin 4) ℝ))
      = (a*d-b*c)^2 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove, Fin.castSucc, Fin.succ]
  ring

/-- Actual cleared two-by-two cut determinant polynomial, not merely
a free scalar contrast. A is its linear coefficient matrix; B is its
constant coefficient matrix. -/
noncomputable def cutPencil (p q r s a b c d u v w x : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ[X] :=
  (X : ℝ[X]) • ( (!![2*p,2*q,a,b;2*r,2*s,c,d;a,c,0,0;b,d,0,0] :
            Matrix (Fin 4) (Fin 4) ℝ).map C) +
    (!![0,0,a,b;0,0,c,d;a,c,2*u,2*v;b,d,2*w,2*x] :
            Matrix (Fin 4) (Fin 4) ℝ).map C

theorem actual_cut_highest_coefficient (p q r s a b c d u v w x : ℝ) :
    (cutPencil p q r s a b c d u v w x).det.coeff 4 = (a*d-b*c)^2 := by
  unfold cutPencil
  have hc := Polynomial.coeff_det_X_add_C_card
      (!![2*p,2*q,a,b;2*r,2*s,c,d;a,c,0,0;b,d,0,0] : Matrix (Fin 4) (Fin 4) ℝ)
      (!![0,0,a,b;0,0,c,d;a,c,2*u,2*v;b,d,2*w,2*x] : Matrix (Fin 4) (Fin 4) ℝ)
  simp only [Fintype.card_fin] at hc
  rw [hc]
  exact cross_leading_det a b c d (2*p) (2*q) (2*r) (2*s)

#print axioms cross_leading_det
#print axioms actual_cut_highest_coefficient
end SignedFiber
