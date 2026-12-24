import LocalPos
import Mathlib
namespace SignedFiber
open Matrix Finset Filter Topology
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def feasible (σ : Matrix ι ι ℝ) : Set (Matrix ι ι ℝ) :=
  {K | K.PosSemidef ∧ (∀ i, K i i=1) ∧ (∀ i j, i≠j → 0≤σ i j*K i j)}

def objective (σ W K : Matrix ι ι ℝ) : ℝ :=
  K.det * ∏ i, ∏ j, (σ i j*K i j)^W i j

omit [Fintype ι] [DecidableEq ι] in
theorem feasible_closed (σ : Matrix ι ι ℝ) : IsClosed (feasible σ) := by
  simp only [feasible,Set.ofPred_and,Set.ofPred_forall]
  refine posSemidef_is_closed.inter (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun i => isClosed_eq (continuous_id.matrix_elem i i) continuous_const
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_const.mul (continuous_id.matrix_elem i j))

omit [Fintype ι] [DecidableEq ι] in
theorem feasible_bound {σ K : Matrix ι ι ℝ} (hm : K∈feasible σ) (i j : ι) :
    K i j∈Set.Icc (-1:ℝ) 1 := by
  have h := (hm.1.submatrix (![i,j] : Fin 2 → ι)).det_nonneg
  have hji : K j i=K i j := by simpa using hm.1.isHermitian.apply i j
  rw [det_fin_two] at h
  simp only [submatrix_apply,Matrix.cons_val_zero,Matrix.cons_val_one,hm.2.1,hji] at h
  constructor <;> nlinarith

omit [Fintype ι] [DecidableEq ι] in
theorem feasible_compact (σ : Matrix ι ι ℝ) : IsCompact (feasible σ) := by
  have hbox : IsCompact {x : ι → ι → ℝ | ∀ i j, x i j∈Set.Icc (-1:ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  exact hbox.of_isClosed_subset (feasible_closed σ) (fun _ hm => feasible_bound hm)

theorem objective_continuous (σ W : Matrix ι ι ℝ) (hw : ∀ i j, 0≤W i j) :
    Continuous (objective σ W) := by
  unfold objective
  exact continuous_id.matrix_det.mul (continuous_finsetProd _ fun i _ =>
    continuous_finsetProd _ fun j _ =>
      (continuous_const.mul (continuous_id.matrix_elem i j)).rpow_const (fun _ => Or.inr (hw i j)))

/-- Every prescribed weak sign chamber contains a strict interior
positive-objective competitor, for every nonnegative W. -/
theorem positive_example (σ W : Matrix ι ι ℝ) (hs : σ.IsSymm)
    (hsq : ∀ i j, i≠j → σ i j*σ i j=1)
    (hw : ∀ i j, 0≤W i j) (hd : ∀ i, W i i=0) :
    ∃ K∈feasible σ, 0<objective σ W K := by
  let S : Matrix ι ι ℝ := Matrix.of (fun i j => if i=j then 0 else σ i j)
  have hS : S.IsSymm := by
    ext i j
    change (if j=i then 0 else σ j i)=(if i=j then 0 else σ i j)
    by_cases h : i=j
    · subst j; simp
    · rw [ite_eq_right (Ne.symm h),ite_eq_right h,hs.apply i j]
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, (1+t • S).PosDef :=
    (GaussianLoops.eventually_posDef_add_smul PosDef.one hS).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,hp,ht⟩ := (h.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t from self_mem_nhdsWithin)).exists
  let K := 1+t • S
  have he (i j : ι) (hij : i≠j) : σ i j*K i j=t := by
    change σ i j*(1+t • S) i j=t
    rw [Matrix.add_apply,Matrix.one_apply_ne hij,zero_add,Matrix.smul_apply,smul_eq_mul]
    change σ i j*(t*(if i=j then 0 else σ i j))=t
    rw [ite_eq_right hij]
    calc
      _ = t*(σ i j*σ i j) := by ring
      _ = t := by rw [hsq i j hij,mul_one]
  refine ⟨K,⟨hp.posSemidef,?_,?_⟩,mul_pos hp.det_pos ?_⟩
  · intro i
    change (1+t • S) i i=1
    rw [Matrix.add_apply,Matrix.one_apply_eq,Matrix.smul_apply,smul_eq_mul]
    change 1+t*(if i=i then 0 else σ i i)=1
    simp
  · intro i j hij; rw [he i j hij]; exact ht.le
  · refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
    rcases (hw i j).eq_or_lt with hz|hpos
    · rw [← hz,Real.rpow_zero]; exact zero_lt_one
    · have hij : i≠j := by rintro rfl; exact hpos.ne' (hd i)
      change 0<(σ i j*K i j)^W i j
      rw [he i j hij]
      exact Real.rpow_pos_of_pos ht _

theorem positive_maximizer (σ W : Matrix ι ι ℝ) (hs : σ.IsSymm)
    (hsq : ∀ i j, i≠j → σ i j*σ i j=1)
    (hw : ∀ i j, 0≤W i j) (hd : ∀ i, W i i=0) :
    ∃ K∈feasible σ, K.PosDef ∧ IsMaxOn (objective σ W) (feasible σ) K ∧
      ∀ i j, 0<W i j → 0<σ i j*K i j := by
  obtain ⟨B,hb,hpos⟩ := positive_example σ W hs hsq hw hd
  obtain ⟨K,hm,hmax⟩ := (feasible_compact σ).exists_isMaxOn ⟨B,hb⟩
    (objective_continuous σ W hw).continuousOn
  have hn : objective σ W K≠0 := (hpos.trans_le (hmax hb)).ne'
  unfold objective at hn
  obtain ⟨hdet,hprod⟩ := mul_ne_zero_iff.mp hn
  refine ⟨K,hm,hm.1.posDef_iff_det_ne_zero.mpr hdet,hmax,?_⟩
  intro i j hij
  have hne : i≠j := by rintro rfl; exact hij.ne' (hd i)
  have hrow := Finset.prod_ne_zero_iff.mp hprod i (mem_univ i)
  have hentry := Finset.prod_ne_zero_iff.mp hrow j (mem_univ j)
  refine lt_of_le_of_ne (hm.2.2 i j hne) ?_
  intro hz
  rw [← hz,Real.zero_rpow hij.ne'] at hentry
  exact hentry rfl

#print axioms positive_maximizer
end
end SignedFiber
