import Charge
import Extremes
import Mathlib.Tactic.FinCases

/-!
# Equal rotation covariance with an arbitrarily large entropy gap

The two four-site examples use the all-ones matrix and the signed
Hadamard matrix on the same complete bipartite graph. Both give precisely
the prescribed weight w on every edge. Their left two-site marginal
determinants attain opposite endpoints at the same total excess 4w.
-/

noncomputable section
namespace GaussianLoops.FourGap
open Matrix

abbrev V := Fin 2 ⊕ Fin 2
abbrev M := Matrix V V ℝ
abbrev Block := Matrix (Fin 2) (Fin 2) ℝ

/-- The false branch uses the all-ones matrix, and true uses a Hadamard matrix. -/
def A (b : Bool) : Block := if b then !![1, 1; 1, -1] else !![1, 1; 1, 1]

def c (b : Bool) : ℝ := if b then 2 else 4
def u (b : Bool) (w : ℝ) := Real.sqrt (w / (1 + c b * w))
def r (b : Bool) (w : ℝ) := (1 + c b * w) * u b w

def D (b : Bool) (w : ℝ) := -(u b w • A b)
def K (b : Bool) (w : ℝ) : M := fromBlocks 1 (D b w) (D b w) 1

/-- The diagonal and off-diagonal blocks of the full inverse. -/
def X (b : Bool) (w : ℝ) : Block := 1 + w • (A b * A b)
def Y (b : Bool) (w : ℝ) : Block := r b w • A b

variable {w : ℝ}

theorem precision_form (b : Bool) (w : ℝ) :
    K b w = 1 - u b w • fromBlocks 0 (A b) (A b) 0 := by
  rw [K, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_smul, fromBlocks_neg, fromBlocks_add]
  simp [D]

theorem unit_diag (b : Bool) (w : ℝ) (i : V) : K b w i i = 1 := by
  cases i <;> simp [K]

private theorem symm (b : Bool) : (A b)ᴴ = A b := by
  rw [conjTranspose_eq_transpose_of_trivial]
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;> rfl

private theorem cube (b : Bool) : A b * (A b * A b) = c b • A b := by
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [A, c, Matrix.mul_apply, Fin.sum_univ_two]

private theorem scale_product (b : Bool) (hw : 0 < w) : u b w * r b w = w := by
  have hc : 0 < c b := by cases b <;> norm_num [c]
  have h : 0 < 1 + c b * w := by positivity
  rw [r, mul_left_comm, ← sq, u, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ h.ne']

private theorem DX (b : Bool) (w : ℝ) : D b w * X b w = -Y b w := by
  rw [D, X, Y, neg_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_smul, cube, smul_smul, smul_add, smul_smul, ← add_smul]
  rw [show u b w + u b w * (w * c b) = r b w by unfold r; ring]

private theorem DY (b : Bool) (hw : 0 < w) : D b w * Y b w = 1 - X b w := by
  rw [D, Y, neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, scale_product b hw, X]
  abel

private theorem inverse_witness (b : Bool) (hw : 0 < w) :
    K b w * fromBlocks (X b w) (Y b w) (Y b w) (X b w) = 1 := by
  rw [K, fromBlocks_multiply, ← fromBlocks_one]
  simp only [Matrix.one_mul, DX, DY b hw]
  congr 1 <;> abel

theorem inverse (b : Bool) (hw : 0 < w) :
    (K b w)⁻¹ = fromBlocks (X b w) (Y b w) (Y b w) (X b w) :=
  Matrix.inv_eq_right_inv (inverse_witness b hw)

/-- Positive definiteness follows from the explicit inverse Schur complement. -/
theorem positive (b : Bool) (hw : 0 < w) : (K b w).PosDef := by
  have hx : (X b w).PosDef := by
    have ha := posSemidef_conjTranspose_mul_self (A b)
    rw [symm] at ha
    exact PosDef.one.add_posSemidef (ha.smul hw.le)
  have hschur : (X b w)⁻¹ = 1 - D b w * D b w := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, DX, mul_neg, DY b hw]
    abel
  have hd : (D b w)ᴴ = D b w := by
    rw [D, conjTranspose_neg, conjTranspose_smul, star_trivial, symm]
  have hs : (K b w).PosSemidef := by
    let _ := (PosDef.one : (1 : Block).PosDef).isUnit.invertible
    have h := Matrix.PosDef.fromBlocks₁₁ (D b w) 1 (PosDef.one : (1 : Block).PosDef)
    rw [hd, inv_one, Matrix.mul_one, ← hschur] at h
    exact h.mpr hx.inv.posSemidef
  apply hs.posDef_iff_det_ne_zero.mpr
  have h := congrArg Matrix.det (inverse_witness b hw)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

def weights (w : ℝ) : M :=
  fromBlocks 0 (fun _ _ => w : Block) (fun _ _ => w : Block) 0

private theorem entry_product (b : Bool) (hw : 0 < w) (i j : Fin 2) :
    -D b w i j * Y b w i j = w := by
  have h : A b i j * A b i j = 1 := by
    cases b <;> fin_cases i <;> fin_cases j <;> norm_num [A]
  simp only [D, Y, Matrix.neg_apply, neg_neg, Matrix.smul_apply, smul_eq_mul]
  rw [mul_mul_mul_comm, scale_product b hw, h, mul_one]

/-- Both sign patterns give the same uniform interaction on the four cross edges. -/
theorem interaction_eq (b : Bool) (hw : 0 < w) :
    interaction (K b w) = weights w := by
  ext i j
  simp only [interaction, inverse b hw]
  cases i with
  | inl i =>
    cases j with
    | inl j => by_cases h : i = j <;> simp [h, K, weights] <;> rfl
    | inr j =>
      simp [K, weights, entry_product b hw]
      rfl
  | inr i =>
    cases j with
    | inl j =>
      simp [K, weights, entry_product b hw]
      rfl
    | inr j => by_cases h : i = j <;> simp [h, K, weights] <;> rfl

theorem equal_covariance (hw : 0 < w) :
    chargeCov (K false w) = chargeCov (K true w) := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [charge_cov_diag (positive false hw), charge_cov_diag (positive true hw),
        interaction_eq false hw, interaction_eq true hw]
  rw [charge_cov_offdiag _ h, charge_cov_offdiag _ h, interaction_eq false hw, interaction_eq true hw]

theorem block_det (b : Bool) (hw : 0 < w) :
    (((K b w)⁻¹).toBlocks₁₁ * (K b w).toBlocks₁₁).det =
      if b then (1 + 2*w)^2 else 1 + 4*w := by
  rw [inverse b hw]
  change (X b w * 1).det = _
  rw [Matrix.mul_one, det_fin_two]
  cases b <;> norm_num [X, A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

/-- The first of the two pairs of sites. -/
def left : Finset V := {Sum.inl 0, Sum.inl 1}

private def leftEquiv : Fin 2 ≃ ↥left where
  toFun i := ⟨Sum.inl i, by fin_cases i <;> simp [left]⟩
  invFun i := Sum.elim id id i.val
  left_inv _ := rfl
  right_inv i := by
    apply Subtype.ext
    have hi := i.property
    simp [left] at hi
    rcases hi with h | h <;> simp [h]

theorem left_det (b : Bool) (hw : 0 < w) :
    (modeMatrix (K b w) left).det = if b then (1 + 2*w)^2 else 1 + 4*w := by
  rw [modeMatrix, Matrix.det_mul, ← Matrix.det_submatrix_equiv_self leftEquiv,
    ← Matrix.det_submatrix_equiv_self leftEquiv ((K b w).submatrix Subtype.val Subtype.val)]
  have h := block_det b hw
  rw [Matrix.det_mul] at h
  exact h

theorem left_excess (b : Bool) (hw : 0 < w) : excess (K b w) left = 4*w := by
  have hc : leftᶜ = {Sum.inr 0, Sum.inr 1} := by
    ext i
    cases i with
    | inl i => fin_cases i <;> simp [left]
    | inr i => fin_cases i <;> simp [left]
  rw [excess_cut (positive b hw), hc, interaction_eq b hw]
  have ha (i j : Fin 2) : weights w (.inl i) (.inr j) = w := rfl
  simp [left, ha]
  ring

/-- Exact purities of the two-site marginals in the moment convention. -/
theorem left_purity (b : Bool) (hw : 0 < w) :
    moment₂ (K b w) left =
      if b then 1 / (1 + 2*w) else 1 / Real.sqrt (1 + 4*w) := by
  have hp := positive b hw
  obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.mp
    (show (modes (K b w) left).card = 2 by rw [modes_card hp]; simp [left])
  have hx := (modes_spec hp left).2 x (by simp [hxy])
  have hd : (modes (K b w) left).prod = if b then (1 + 2*w)^2 else 1 + 4*w := by
    rw [modes, ← det_eq_prod_roots_charpoly_of_splits (modes_spec hp left).1, left_det b hw]
  simp [hxy] at hd
  simp [moment₂, hxy]
  rw [← mul_inv, ← Real.sqrt_mul hx.le, hd]
  cases b <;> simp [Real.sqrt_sq (show 0 ≤ 1 + 2*w by positivity)]

/-- The two sign patterns attain the two entropy bounds for two modes. -/
theorem left_entropy (b : Bool) (hw : 0 < w) :
    -Real.log (moment₂ (K b w) left) =
      if b then Real.log (1 + 2*w) else Real.log (1 + 4*w) / 2 := by
  rw [log_moment₂ (positive b hw), modes,
    ← det_eq_prod_roots_charpoly_of_splits (modes_spec (positive b hw) left).1, left_det b hw]
  cases b <;> simp [Real.log_pow]

theorem entropy_gap (hw : 0 < w) :
    -Real.log (moment₂ (K true w) left) - (-Real.log (moment₂ (K false w) left)) =
      Real.log ((1 + 2*w)^2 / (1 + 4*w)) / 2 := by
  rw [left_entropy true hw, left_entropy false hw,
    Real.log_div (by positivity) (by positivity), Real.log_pow]
  norm_num
  ring

/-- At identical charge covariance, the second Rényi entropy gap can
exceed any prescribed real number, already on four labelled sites. -/
theorem unbounded_gap (B : ℝ) :
    ∃ w : ℝ, 0 < w ∧ (K false w).PosDef ∧ (K true w).PosDef ∧
      (∀ i, K false w i i = 1) ∧ (∀ i, K true w i i = 1) ∧
      chargeCov (K false w) = chargeCov (K true w) ∧
      B < -Real.log (moment₂ (K true w) left) - (-Real.log (moment₂ (K false w) left)) := by
  let w := Real.exp (2*B)
  have hw : 0 < w := Real.exp_pos _
  refine ⟨w, hw, positive false hw, positive true hw, unit_diag false w, unit_diag true w,
    equal_covariance hw, ?_⟩
  have hratio : w < (1 + 2*w)^2 / (1 + 4*w) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hlog := Real.log_lt_log hw hratio
  rw [show Real.log w = 2*B from Real.log_exp _] at hlog
  rw [entropy_gap hw]
  linarith

end GaussianLoops.FourGap
end

#print axioms GaussianLoops.FourGap.interaction_eq
#print axioms GaussianLoops.FourGap.equal_covariance
#print axioms GaussianLoops.FourGap.left_det
#print axioms GaussianLoops.FourGap.left_excess
#print axioms GaussianLoops.FourGap.left_purity
#print axioms GaussianLoops.FourGap.entropy_gap
#print axioms GaussianLoops.FourGap.unbounded_gap
