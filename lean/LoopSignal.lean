import Loops
import Rigidity
import Rotation

/-!
# Joint signal as a series of twisted closed walks
The ordered tuples follow the convention of the Gaussian cut project.
-/
noncomputable section
namespace GaussianLoops
open Matrix Finset
variable {ι : Type*}
/-- Product along the path from i through the tuple of intermediate vertices to j. -/
def pathProduct (P : Matrix ι ι ℝ) : (n : ℕ) → ι → ι → (Fin n → ι) → ℝ
  | 0, i, j, _ => P i j
  | n + 1, i, j, v => P i (v 0) * pathProduct P n (v 0) j (Fin.tail v)

/-- The starting point is distinguished, so cyclic shifts are not identified. -/
abbrev Rooted (ι : Type*) (n : ℕ) := ι × (Fin n → ι)

/-- The intensity assigned to one ordered tuple of length n+1. -/
def weight (P : Matrix ι ι ℝ) {n : ℕ} (w : Rooted ι n) : ℝ :=
  pathProduct P n w.1 w.1 w.2 / (2 * ((n : ℝ) + 1))

theorem weight_nonneg {P : Matrix ι ι ℝ} (h : ∀ i j, 0 ≤ P i j) {n : ℕ}
    (w : Rooted ι n) : 0 ≤ weight P w := by
  have aux (k : ℕ) (i j : ι) (v : Fin k → ι) : 0 ≤ pathProduct P k i j v := by
    induction k generalizing i with
    | zero => exact h i j
    | succ k ih => exact mul_nonneg (h i (v 0)) (ih (v 0) (Fin.tail v))
  exact div_nonneg (aux _ _ _ _) (by positivity)


variable [DecidableEq ι] [Fintype ι] {K P : Matrix ι ι ℝ}

omit [Fintype ι] in
theorem Canonical.coupling (hk : Canonical K) (i j : ι) : 0 ≤ (1-K) i j := by
  by_cases h : i = j
  · subst j
    simp [hk.diag]
  simp [h, hk.off _ _ h]

theorem Canonical.stable (hk : Canonical K) : Stable (1 - K) := by
  let P := 1 - K
  have hP : P.IsHermitian := isHermitian_one.sub hk.pd.isHermitian
  have hm : (1 - P).PosDef := by simpa only [P, sub_sub_cancel] using hk.pd
  refine ⟨hm, PosDef.of_dotProduct_mulVec_pos (isHermitian_one.add hP) ?_⟩
  intro x hx
  let y := fun i => |x i|
  have hy : y ≠ 0 := by
    intro h
    apply hx
    ext i
    exact abs_eq_zero.mp (congrFun h i)
  refine lt_of_lt_of_le (hm.dotProduct_mulVec_pos hy) ?_
  rw [sub_mulVec, add_mulVec, one_mulVec, one_mulVec, dotProduct_sub, dotProduct_add]
  have he : star y ⬝ᵥ y = star x ⬝ᵥ x := by
    refine sum_congr rfl fun i _ => ?_
    simp [y]
  rw [he, sub_eq_add_neg]
  apply add_le_add_right
  simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have ha := neg_abs_le (x i * (P i j * x j))
  rwa [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ P i j from hk.coupling i j)] at ha

theorem stable_twist (hs : Stable P) (θ : ι → ℝ) : Stable (twist P θ) := by
  have ha : twist (1 - P) θ = 1 - twist P θ := by
    ext i j
    by_cases he : i = j <;> simp [he, twist]
  have hb : twist (1 + P) θ = 1 + twist P θ := by
    ext i j
    by_cases he : i = j <;> simp [he, twist]
  exact ⟨ha ▸ twist_posDef hs.1 θ, hb ▸ twist_posDef hs.2 θ⟩

omit [DecidableEq ι] in
private lemma sum_cons {n : ℕ} (f : (Fin (n + 1) → ι) → ℝ) :
    ∑ v, f v = ∑ x : ι, ∑ v : Fin n → ι, f (Fin.cons (α := fun _ => ι) x v) := by
  let E : ι × (Fin n → ι) ≃ (Fin (n + 1) → ι) := Fin.consEquiv (fun _ => ι)
  exact (Fintype.sum_equiv E (f ∘ E) f (fun _ => rfl)).symm.trans (Fintype.sum_prod_type _)


private lemma power_paths (P : Matrix ι ι ℝ) (n : ℕ) (i j : ι) :
    (P ^ (n + 1)) i j = ∑ v : Fin n → ι, pathProduct P n i j v := by
  induction n generalizing i with
  | zero => simp [pathProduct]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, sum_cons]
    simp only [ih, Finset.mul_sum, pathProduct, Fin.tail_cons, Fin.cons_zero]

def phaseStep (θ : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => Real.cos ((θ i - θ j) / 2)

omit [DecidableEq ι] [Fintype ι] in
lemma twisted_path (P : Matrix ι ι ℝ) (θ : ι → ℝ) (n : ℕ) (i j : ι) (v : Fin n → ι) :
    pathProduct (twist P θ) n i j v =
      pathProduct P n i j v * pathProduct (phaseStep θ) n i j v := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [pathProduct, ih, twist, phaseStep]
    ring

/-- One summand for each closed walk, including the factor of two for
two copies. -/
theorem joint_walk_expansion (hk : Canonical K) (θ : ι → ℝ) :
    HasSum (fun n : ℕ => ∑ w : Rooted ι n,
        2 * weight (1-K) w * (pathProduct (phaseStep θ) n w.1 w.1 w.2 - 1))
      (Real.log (Real.sqrt ((twoCopies K).det / (rotationMean K θ).det))) := by
  let P := 1 - K
  have he : 1 - twist P θ = twist K θ := by
    ext i j
    by_cases hij : i = j <;> simp [twist, P, hij]
  have ht := (hasSum_trace (stable_twist hk.stable θ)).sub (hasSum_trace hk.stable)
  rw [he, sub_sub_cancel] at ht
  rw [rotation_sqrt_ratio hk.pd, Real.log_div hk.pd.det_pos.ne' (twist_posDef hk.pd θ).det_pos.ne',
      show Real.log K.det - Real.log (twist K θ).det =
        -Real.log (twist K θ).det - -Real.log K.det by ring]
  apply ht.congr_fun
  intro n
  simp only [Matrix.trace, Matrix.diag_apply, power_paths, Fintype.sum_prod_type,
    sum_div, ← sum_sub_distrib, twisted_path]
  refine sum_congr rfl fun i _ => sum_congr rfl fun v _ => ?_
  unfold weight
  dsimp
  field_simp

end GaussianLoops
end
#print axioms GaussianLoops.Canonical.stable
#print axioms GaussianLoops.joint_walk_expansion
