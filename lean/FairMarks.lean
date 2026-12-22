import LoopSignal

/-!
# Fair step marks and the joint characteristic exponent

For a path with n intermediate vertices we average over all binary strings of
length n+1, one bit per step. The edge characteristic functions multiply.
Their complex phases telescope on an open path and disappear on a closed one.
-/

noncomputable section
namespace GaussianLoops
open Finset Complex

variable {ι : Type*}

/-- Characteristic function of a single fair bit times the phase difference. -/
def fairStep (θ : ι → ℝ) (i j : ι) : ℂ :=
  (1 + Complex.exp (↑(θ i - θ j) * I)) / 2

/-- Product of the independent step characteristic functions. -/
def fairProduct (θ : ι → ℝ) : (n : ℕ) → ι → ι → (Fin n → ι) → ℂ
  | 0, i, j, _ => fairStep θ i j
  | n + 1, i, j, v => fairStep θ i (v 0) * fairProduct θ n (v 0) j (Fin.tail v)

private def endpoint (θ : ι → ℝ) (i j : ι) : ℂ :=
  Complex.exp (↑((θ i - θ j) / 2) * I)

private theorem fairStep_factor (θ : ι → ℝ) (i j : ι) :
    fairStep θ i j = endpoint θ i j * ↑(phaseStep θ i j) := by
  unfold fairStep endpoint phaseStep
  rw [ofReal_cos, Complex.cos, ← mul_div_assoc, mul_add, ← Complex.exp_add,
    ← Complex.exp_add]
  push_cast
  rw [show ((θ i : ℂ) - θ j) / 2 * I + ((θ i : ℂ) - θ j) / 2 * I =
      ((θ i : ℂ) - θ j) * I by ring,
    show ((θ i : ℂ) - θ j) / 2 * I + -(((θ i : ℂ) - θ j) / 2) * I = 0 by ring,
    Complex.exp_zero, add_comm]

private theorem endpoint_mul (θ : ι → ℝ) (i j k : ι) :
    endpoint θ i j * endpoint θ j k = endpoint θ i k := by
  unfold endpoint
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem fairProduct_open (θ : ι → ℝ) (n : ℕ) (i j : ι) (v : Fin n → ι) :
    fairProduct θ n i j v = Complex.exp (↑((θ i - θ j) / 2) * I) *
      ↑(pathProduct (phaseStep θ) n i j v) := by
  change fairProduct θ n i j v = endpoint θ i j * _
  induction n generalizing i with
  | zero => exact fairStep_factor θ i j
  | succ n ih =>
    rw [fairProduct, fairStep_factor, ih, pathProduct, ofReal_mul,
      mul_mul_mul_comm, endpoint_mul]

theorem fairProduct_closed (θ : ι → ℝ) (n : ℕ) (i : ι) (v : Fin n → ι) :
    fairProduct θ n i i v = ↑(pathProduct (phaseStep θ) n i i v) := by
  simp [fairProduct_open]

variable [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}

/-- The full complex series of marked-loop characteristic exponents is real. -/
theorem joint_fair_expansion (hk : Canonical K) (θ : ι → ℝ) :
    HasSum (fun n : ℕ => ∑ w : Rooted ι n,
        2 * (weight (1-K) w : ℂ) * (fairProduct θ n w.1 w.1 w.2 - 1))
      (Real.log (Real.sqrt ((twoCopies K).det / (rotationMean K θ).det)) : ℂ) := by
  simpa only [fairProduct_closed, ofReal_sum, ofReal_mul, ofReal_sub, ofReal_one,
    ofReal_ofNat] using Complex.hasSum_ofReal.mpr (joint_walk_expansion hk θ)


/-- The signed sum of phase differences selected by a specific mark string. -/
def markAngle (θ : ι → ℝ) :
    (n : ℕ) → ι → ι → (Fin n → ι) → (Fin (n+1) → Bool) → ℝ
  | 0, i, j, _, b => if b 0 then θ i - θ j else 0
  | n + 1, i, j, v, b => (if b 0 then θ i - θ (v 0) else 0) +
      markAngle θ n (v 0) j (Fin.tail v) (Fin.tail b)

private theorem split_marks {n : ℕ} (f : (Fin (n+1) → Bool) → ℂ) :
    ∑ b, f b = ∑ x : Bool, ∑ b : Fin n → Bool, f (Fin.cons (α := fun _ => Bool) x b) := by
  let E : Bool × (Fin n → Bool) ≃ (Fin (n+1) → Bool) := Fin.consEquiv (fun _ => Bool)
  exact (Fintype.sum_equiv E (f ∘ E) f (fun _ => rfl)).symm.trans (Fintype.sum_prod_type _)

omit [Fintype ι] [DecidableEq ι] in
private theorem marked_sum (θ : ι → ℝ) (n : ℕ) (i j : ι) (v : Fin n → ι) :
    (∑ b : Fin (n+1) → Bool, Complex.exp (↑(markAngle θ n i j v b) * I)) =
      2^(n+1) * fairProduct θ n i j v := by
  induction n generalizing i with
  | zero =>
    rw [split_marks, Fintype.sum_bool]
    simp [markAngle, fairProduct, fairStep]
    ring
  | succ n ih =>
    rw [split_marks, Fintype.sum_bool]
    simp only [markAngle, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ↓reduceIte,
      zero_add, ofReal_add, add_mul, Complex.exp_add, ← Finset.mul_sum, ih, fairProduct,
      fairStep, pow_succ _ (n+1)]
    ring

/-- Average over all assignments of the independent bits on a path. -/
def fairAverage (θ : ι → ℝ) (n : ℕ) (i j : ι) (v : Fin n → ι) : ℂ :=
  (∑ b : Fin (n+1) → Bool, Complex.exp (↑(markAngle θ n i j v b) * I)) / 2^(n+1)

omit [Fintype ι] [DecidableEq ι] in
theorem fairAverage_eq (θ : ι → ℝ) (n : ℕ) (i j : ι) (v : Fin n → ι) :
    fairAverage θ n i j v = fairProduct θ n i j v := by
  rw [fairAverage, marked_sum, mul_div_cancel_left₀ _ (by norm_num)]

/-- The same expansion with the characteristic function evaluated as the
uniform average over the actual bit strings marking each ordered walk. -/
theorem joint_marked_expansion (hk : Canonical K) (θ : ι → ℝ) :
    HasSum (fun n : ℕ => ∑ w : Rooted ι n,
        2 * (weight (1-K) w : ℂ) * (fairAverage θ n w.1 w.1 w.2 - 1))
      (Real.log (Real.sqrt ((twoCopies K).det / (rotationMean K θ).det)) : ℂ) := by
  simpa only [fairAverage_eq] using joint_fair_expansion hk θ

end GaussianLoops
end

#print axioms GaussianLoops.fairProduct_open
#print axioms GaussianLoops.fairProduct_closed
#print axioms GaussianLoops.joint_fair_expansion
#print axioms GaussianLoops.fairAverage_eq
#print axioms GaussianLoops.joint_marked_expansion
