import LocalPos
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith

/-!
# Existence of a positive maximizer

A closed set of correlation matrices lies in a compact product of entry
intervals. The continuous determinant objective has a positive value on
a short segment starting at the identity. Every maximizer is consequently
nonsingular and has a strictly negative entry on each prescribed edge.
-/

namespace GaussianLoops
open Matrix Finset Filter Topology

variable {ι : Type*} {W K : Matrix ι ι ℝ}

theorem feasible_closed (W : Matrix ι ι ℝ) : IsClosed (feasible W) := by
  simp only [feasible, Set.ofPred_and, Set.ofPred_forall]
  refine posSemidef_is_closed.inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun i => isClosed_eq (continuous_id.matrix_elem i i) continuous_const
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_id.matrix_elem i j) continuous_const
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq (continuous_id.matrix_elem i j) continuous_const

/-- Every two-site principal determinant of a correlation matrix is nonnegative. -/
theorem feasible_bound (hm : K ∈ feasible W) (i j : ι) : K i j ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := (hm.1.submatrix (![i,j] : Fin 2 → ι)).det_nonneg
  have hji : K j i = K i j := by simpa using hm.1.isHermitian.apply i j
  rw [det_fin_two] at h
  simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hm.2.1, hji] at h
  constructor <;> nlinarith

theorem feasible_compact (W : Matrix ι ι ℝ) : IsCompact (feasible W) := by
  have hbox : IsCompact {x : ι → ι → ℝ | ∀ i j, x i j ∈ Set.Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_pi_infinite fun _ => isCompact_Icc)
  exact hbox.of_isClosed_subset (feasible_closed W) (fun _ hm => feasible_bound hm)

variable [Fintype ι] [DecidableEq ι]

/-- Nonnegativity of the powers guarantees continuity even at zero entries. -/
theorem objective_continuous (hw : ∀ i j, 0 ≤ W i j) : Continuous (objective W) := by
  unfold objective
  exact continuous_id.matrix_det.mul (continuous_finsetProd _ fun i _ =>
    continuous_finsetProd _ fun j _ =>
      (continuous_id.matrix_elem i j).neg.rpow_const (fun _ => Or.inr (hw i j)))

theorem positive_example (hs : W.IsSymm) (hw : ∀ i j, 0 ≤ W i j) (hd : ∀ i, W i i = 0) :
    ∃ K ∈ feasible W, 0 < objective W K := by
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 + t • (-W)).PosDef :=
    (eventually_posDef_add_smul PosDef.one hs.neg).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, hp, ht⟩ := (h.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  let K := 1 + t • (-W)
  have he (i j : ι) (hij : i ≠ j) : K i j = -(t * W i j) := by
    simp [K, Matrix.one_apply_ne hij]
  refine ⟨K, ⟨hp.posSemidef, ?_, ?_, ?_⟩, mul_pos hp.det_pos ?_⟩
  · intro i
    simp [K, hd]
  · intro i j hij
    rw [he i j hij]
    exact neg_nonpos.mpr (mul_nonneg ht.le (hw i j))
  · intro i j hij hzero
    rw [he i j hij, hzero, mul_zero, neg_zero]
  · refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
    rcases (hw i j).eq_or_lt with hz | hpos
    · rw [← hz, Real.rpow_zero]
      exact zero_lt_one
    · have hij : i ≠ j := by
        rintro rfl
        exact hpos.ne' (hd i)
      change 0 < (-K i j) ^ W i j
      rw [he i j hij, neg_neg]
      exact Real.rpow_pos_of_pos (mul_pos ht hpos) _

theorem positive_maximizer (hs : W.IsSymm) (hw : ∀ i j, 0 ≤ W i j)
    (hd : ∀ i, W i i = 0) :
    ∃ K ∈ feasible W, K.PosDef ∧ IsMaxOn (objective W) (feasible W) K ∧
      ∀ i j, 0 < W i j → K i j < 0 := by
  obtain ⟨B, hb, hpos⟩ := positive_example hs hw hd
  obtain ⟨K, hm, hmax⟩ := (feasible_compact W).exists_isMaxOn ⟨B, hb⟩
    (objective_continuous hw).continuousOn
  have hn : objective W K ≠ 0 := (hpos.trans_le (hmax hb)).ne'
  unfold objective at hn
  obtain ⟨hdet, hprod⟩ := mul_ne_zero_iff.mp hn
  refine ⟨K, hm, hm.1.posDef_iff_det_ne_zero.mpr hdet, hmax, ?_⟩
  intro i j hij
  have hne : i ≠ j := by
    rintro rfl
    exact hij.ne' (hd i)
  have hrow := Finset.prod_ne_zero_iff.mp hprod i (mem_univ i)
  have hentry := Finset.prod_ne_zero_iff.mp hrow j (mem_univ j)
  refine lt_of_le_of_ne (hm.2.2.1 i j hne) ?_
  intro hzero
  rw [hzero, neg_zero, Real.zero_rpow hij.ne'] at hentry
  exact hentry rfl

end GaussianLoops

#print axioms GaussianLoops.positive_maximizer
