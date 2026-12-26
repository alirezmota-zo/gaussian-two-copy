import LocalPos
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Stationarity of the weighted determinant problem

A symmetric perturbation of one undirected edge has rank at most two.
The matrix determinant lemma reduces the derivative to a two by two
calculation. Every active edge gives two terms in the logarithmic weight.
-/

noncomputable section
namespace GaussianLoops
open Matrix Filter
open scoped Topology

variable {ι : Type*} [DecidableEq ι]

private def edge (i j : ι) : Matrix ι ι ℝ := single i j 1 + single j i 1

private lemma edge_symm (i j : ι) : (edge i j).IsSymm := by
  unfold Matrix.IsSymm edge
  rw [transpose_add, transpose_single, transpose_single, add_comm]

private lemma edge_diag {i j : ι} (hij : i ≠ j) (a : ι) : edge i j a a = 0 := by
  by_cases h : i = a
  · subst a
    simp [edge, Ne.symm hij]
  · simp [edge, h]

variable [Fintype ι] {K W : Matrix ι ι ℝ}

private lemma edge_det (hp : K.PosDef) (i j : ι) (t : ℝ) :
    (K + t • edge i j).det = K.det *
      ((1 + t * K⁻¹ j i) * (1 + t * K⁻¹ i j) - (t * K⁻¹ j j) * (t * K⁻¹ i i)) := by
  let u : Fin 2 → ι := ![i,j]
  let v : Fin 2 → ι := ![j,i]
  let U : Matrix ι (Fin 2) ℝ := Matrix.of (fun x k => if u k = x then 1 else 0)
  let V : Matrix (Fin 2) ι ℝ := Matrix.of (fun k x => if v k = x then 1 else 0)
  have hUV : U * V = edge i j := by
    ext a b
    simp [U, V, u, v, edge, Matrix.mul_apply, Fin.sum_univ_two,
      single_apply, ite_and]
    congr 1
    · by_cases he : j = b <;> by_cases ha : i = a <;> simp [he, ha]
    · by_cases he : i = b <;> simp [he]
  have hVU (k l : Fin 2) : (V * K⁻¹ * U) k l = K⁻¹ (v k) (u l) := by
    simp [Matrix.mul_apply, U, V, mul_ite, ite_mul]
  rw [← hUV, ← Matrix.mul_smul, det_add_mul _ _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),
    Matrix.smul_mul, Matrix.smul_mul, det_fin_two]
  simp [Matrix.add_apply, Matrix.smul_apply, hVU, u, v]

private lemma edge_logdet_deriv (hp : K.PosDef) (i j : ι) :
    HasDerivAt (fun t : ℝ => Real.log (K + t • edge i j).det) (2 * K⁻¹ i j) 0 := by
  have dh := hasDerivAt_id' (0 : ℝ)
  have hder := (((dh.mul_const (K⁻¹ j i)).const_add 1).mul
    ((dh.mul_const (K⁻¹ i j)).const_add 1)).sub
      ((dh.mul_const (K⁻¹ j j)).mul (dh.mul_const (K⁻¹ i i)))
  have hk := hder.const_mul K.det
  have hl := hk.log (by simp [hp.det_pos.ne'])
  simp only [edge_det hp]
  simp only [Pi.mul_apply, Pi.sub_apply, mul_zero, zero_mul, one_mul, add_zero, sub_zero, mul_one] at hl
  rw [mul_comm K.det, mul_div_cancel_right₀ _ hp.det_pos.ne'] at hl
  rw [hp.inv.isHermitian.isSymm.apply i j, ← two_mul] at hl
  simpa only [hp.inv.isHermitian.isSymm.apply i j] using hl


private def logObjective (W K : Matrix ι ι ℝ) : ℝ :=
  Real.log K.det + ∑ a, ∑ b, W a b * Real.log (-K a b)

private lemma exp_logObjective (hp : K.PosDef) (hw : ∀ a b, 0 ≤ W a b)
    (hn : ∀ a b, 0 < W a b → K a b < 0) : Real.exp (logObjective W K) = objective W K := by
  unfold logObjective objective
  rw [Real.exp_add, Real.exp_log hp.det_pos, Real.exp_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro b _
  rcases (hw a b).eq_or_lt with hz | hpos
  · simp [← hz]
  rw [Real.rpow_def_of_pos (neg_pos.mpr (hn a b hpos)), mul_comm]

omit [Fintype ι] in
private lemma edge_vanish {i j : ι} (hs : W.IsSymm) (hij : 0 < W i j)
    {a b : ι} (hz : W a b = 0) : edge i j a b = 0 := by
  have h₁ : ¬ (i = a ∧ j = b) := by
    rintro ⟨rfl, rfl⟩
    exact hij.ne' hz
  have h₂ : ¬ (j = a ∧ i = b) := by
    rintro ⟨rfl, rfl⟩
    rw [hs.apply] at hz
    exact hij.ne' hz
  simp [edge, h₁, h₂]

omit [DecidableEq ι] in
private lemma eventually_active (D : Matrix ι ι ℝ) (hn : ∀ a b, 0 < W a b → K a b < 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ a b, 0 < W a b → (K + t • D) a b < 0 := by
  apply eventually_all.mpr
  intro a
  apply eventually_all.mpr
  intro b
  by_cases h : 0 < W a b
  · have hcont : ContinuousAt (fun t : ℝ => K a b + t * D a b) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    have hh : ∀ᶠ t : ℝ in 𝓝 0, K a b + t * D a b < 0 :=
      hcont.eventually_lt continuousAt_const (by simpa using hn a b h)
    filter_upwards [hh] with t ht _
    exact ht
  · exact Eventually.of_forall (fun _ hh => (h hh).elim)

private lemma logObjective_deriv (hp : K.PosDef)
    (hw : ∀ a b, 0 ≤ W a b) (hn : ∀ a b, 0 < W a b → K a b < 0) (i j : ι) :
    HasDerivAt (fun t : ℝ => logObjective W (K + t • edge i j))
      (2 * K⁻¹ i j + ∑ a, ∑ b, (W a b / K a b) * edge i j a b) 0 := by
  unfold logObjective
  apply HasDerivAt.add (edge_logdet_deriv hp i j)
  apply HasDerivAt.fun_sum
  intro a _
  apply HasDerivAt.fun_sum
  intro b _
  rcases (hw a b).eq_or_lt with hz | hpos
  · simp [← hz, hasDerivAt_const]
  have hnz : K a b ≠ 0 := (hn a b hpos).ne
  have hd := ((((hasDerivAt_id' (0 : ℝ)).mul_const (edge i j a b)).const_add (K a b)).neg).log
    (by simp [hnz])
  simpa [div_mul_eq_mul_div, mul_div_assoc] using hd.const_mul (W a b)

private lemma edge_pairing (c : ι → ι → ℝ) (i j : ι) :
    (∑ a, ∑ b, c a b * edge i j a b) = c i j + c j i := by
  simp [edge, single_apply, ite_and, mul_add, mul_ite, Finset.sum_add_distrib]


private lemma logObjective_localMax (hs : W.IsSymm) (hw : ∀ a b, 0 ≤ W a b)
    (hd : ∀ a, W a a = 0) (hm : K ∈ feasible W) (hp : K.PosDef)
    (hmax : IsMaxOn (objective W) (feasible W) K)
    (hn : ∀ a b, 0 < W a b → K a b < 0) {i j : ι} (hij : 0 < W i j) :
    IsLocalMax (fun t : ℝ => logObjective W (K + t • edge i j)) 0 := by
  have hne : i ≠ j := by
    rintro rfl
    exact hij.ne' (hd i)
  filter_upwards [eventually_posDef_add_smul hp (edge_symm i j),
    eventually_active (edge i j) hn] with t ht htn
  have hzero (a b : ι) (hab : a ≠ b) (hz : W a b = 0) :
      (K + t • edge i j) a b = 0 := by
    simp [hm.2.2.2 a b hab hz, edge_vanish hs hij hz]
  have hfeas : K + t • edge i j ∈ feasible W := by
    refine ⟨ht.posSemidef, fun a => ?_, fun a b hab => ?_, hzero⟩
    · simp [hm.2.1 a, edge_diag hne]
    · rcases (hw a b).eq_or_lt with hz | hpos
      · exact (hzero a b hab hz.symm).le
      · exact (htn a b hpos).le
  have hh : objective W (K + t • edge i j) ≤ objective W K := hmax hfeas
  rw [← exp_logObjective ht hw htn, ← exp_logObjective hp hw hn, Real.exp_le_exp] at hh
  simpa using hh

/-- At an interior maximizer, each edge coupling times its covariance
equals the corresponding prescribed weight, including inactive zero edges. -/
theorem stationary (hs : W.IsSymm) (hw : ∀ i j, 0 ≤ W i j)
    (hd : ∀ i, W i i = 0) (hm : K ∈ feasible W) (hp : K.PosDef)
    (hmax : IsMaxOn (objective W) (feasible W) K)
    (hn : ∀ i j, 0 < W i j → K i j < 0) :
    ∀ i j, i ≠ j → -K i j * K⁻¹ i j = W i j := by
  intro i j hij
  rcases (hw i j).eq_or_lt with hz | hpos
  · simp [hm.2.2.2 i j hij hz.symm, ← hz]
  have hloc := logObjective_localMax hs hw hd hm hp hmax hn hpos
  have hstat := hloc.hasDerivAt_eq_zero (logObjective_deriv hp hw hn i j)
  rw [edge_pairing (fun a b => W a b / K a b), hs.apply i j,
    hp.isHermitian.isSymm.apply i j] at hstat
  field_simp [(hn i j hpos).ne] at hstat
  linarith

end GaussianLoops
end

#print axioms GaussianLoops.stationary
