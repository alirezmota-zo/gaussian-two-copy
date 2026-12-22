import Marginals
import Mathlib.Tactic.FinCases

/-!
# Signed eight-site systems with identical marginals up to three sites

The two matrices use a Hadamard matrix and a transposition of its columns.
A set of at most three vertices meets one side of the bipartition at most
once, so a change of signs on the set identifies the two mode matrices.
A four-site determinant distinguishes the full spectra.
-/

noncomputable section
namespace HadamardExample
open GaussianLoops Matrix Finset

abbrev V := Fin 4 ⊕ Fin 4
abbrev M := Matrix V V ℝ

/-- The true branch swaps the two middle columns. -/
def H (b : Bool) : Matrix (Fin 4) (Fin 4) ℝ :=
  if b then
    !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]
  else
    !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]

def P (b : Bool) : M := fromBlocks 0 (H b) (H b)ᵀ 0
def K (b : Bool) : M := 1 - (1/4 : ℝ) • P b

theorem unit_diag (b : Bool) (i : V) : K b i i = 1 := by
  cases i <;> simp [K, P]

theorem symmetric (b : Bool) : (P b).IsSymm := by
  simp [Matrix.IsSymm, P, fromBlocks_transpose]

theorem square (b : Bool) : P b * P b = (4 : ℝ) • (1 : M) := by
  have h : H b * H b = (4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    cases b <;> fin_cases i <;> fin_cases j <;>
      norm_num [H, mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  have hs : (H b)ᵀ = H b := by
    ext i j
    cases b <;> fin_cases i <;> fin_cases j <;> rfl
  rw [P, fromBlocks_multiply, hs, h, ← fromBlocks_one, fromBlocks_smul]
  simp

theorem positive (b : Bool) : (K b).PosDef := by
  have hh : (P b)ᴴ = P b := (isHermitian_iff_isSymm.mpr (symmetric b)).eq
  have h : K b = (3/8 : ℝ) • (1 : M) + (1/2 : ℝ) • ((K b)ᴴ * K b) := by
    rw [K, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hh, star_trivial,
      sub_mul, one_mul, mul_sub, mul_one, Matrix.smul_mul,
      Matrix.mul_smul, square]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h]
  exact (PosDef.one.smul (by norm_num : (0:ℝ) < 3/8)).add_posSemidef
    ((posSemidef_conjTranspose_mul_self _).smul (by norm_num))

theorem inverse (b : Bool) : (K b)⁻¹ = (4/3 : ℝ) • (1 + (1/4 : ℝ) • P b) := by
  apply Matrix.inv_eq_right_inv
  rw [K, Matrix.mul_smul, sub_mul, one_mul, mul_add, mul_one, Matrix.smul_mul,
    Matrix.mul_smul, square]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

def side : V → Bool := Sum.elim (fun _ => false) (fun _ => true)

private theorem within (b : Bool) {i j : V} (h : side i = side j) :
    P b i j = 0 := by
  cases i <;> cases j <;> simp [side, P] at *

private theorem across (b : Bool) {i j : V} (h : side i ≠ side j) :
    P b i j * P b i j = 1 := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact (h rfl).elim
    | inr j => cases b <;> fin_cases i <;> fin_cases j <;> norm_num [P, H]
  | inr i =>
    cases j with
    | inl j => cases b <;> fin_cases i <;> fin_cases j <;> norm_num [P, H]
    | inr j => exact (h rfl).elim

/-- On three or fewer sites every edge shares a common endpoint. -/
private theorem center (A : Finset V) (ha : A.card ≤ 3) :
    ∃ c : V, ∀ i ∈ A, ∀ j ∈ A, side i ≠ side j → i = c ∨ j = c := by
  have h := card_filter_add_card_filter_not (s := A) (fun i => side i = true)
  have : ∃ z : Bool, (A.filter (fun i => side i = z)).card ≤ 1 := by
    by_cases ht : (A.filter (fun i => side i = true)).card ≤ 1
    · exact ⟨true, ht⟩
    refine ⟨false, ?_⟩
    simp only [Bool.not_eq_true] at h
    omega
  obtain ⟨z, hz⟩ := this
  have hc : ∃ c : V, ∀ i ∈ A, side i = z → i = c := by
    by_cases hn : ∃ i ∈ A, side i = z
    · obtain ⟨c, hm, hs⟩ := hn
      exact ⟨c, fun i hi hi' => card_le_one.mp hz _ (mem_filter.mpr ⟨hi, hi'⟩)
        _ (mem_filter.mpr ⟨hm, hs⟩)⟩
    · exact ⟨Sum.inl 0, fun i hi hi' => (hn ⟨i, hi, hi'⟩).elim⟩
  obtain ⟨c, hc⟩ := hc
  refine ⟨c, fun i hi j hj hne => ?_⟩
  have : side i = z ∨ side j = z := by
    cases z <;> cases hi' : side i <;> cases hj' : side j <;> simp_all
  exact this.imp (hc i hi) (hc j hj)

private def sign (c i : V) : ℝ :=
  if side c = side i then 1 else P true c i * P false c i

private theorem sign_sq (c i : V) : sign c i * sign c i = 1 := by
  unfold sign
  split
  · exact one_mul _
  · rename_i h
    rw [mul_mul_mul_comm, across true h, across false h, one_mul]

private theorem switch (A : Finset V) (ha : A.card ≤ 3) :
    ∃ D : Matrix ↥A ↥A ℝ, D * D = 1 ∧
      (P true).submatrix Subtype.val Subtype.val =
        D * (P false).submatrix Subtype.val Subtype.val * D := by
  obtain ⟨c, hc⟩ := center A ha
  have hc' (i : V) (h : side c ≠ side i) :
      P true c i = sign c c * P false c i * sign c i := by
    simp only [sign, ↓reduceIte, ite_eq_right h, one_mul]
    rw [mul_left_comm, across false h, mul_one]
  refine ⟨diagonal (fun i => sign c i.val), ?_, ?_⟩
  · simp [diagonal_mul_diagonal, sign_sq]
  ext i j
  rw [mul_diagonal, diagonal_mul, submatrix_apply, submatrix_apply]
  by_cases h : side i.val = side j.val
  · rw [within _ h, within _ h, mul_zero, zero_mul]
  rcases hc _ i.property _ j.property h with hi | hj
  · rw [hi] at h ⊢
    exact hc' _ h
  · have eq (b : Bool) : P b i.val j.val = P b j.val i.val := by
      simpa using (symmetric b).apply j.val i.val
    rw [eq true, eq false, hj]
    rw [hj] at h
    rw [hc' _ (Ne.symm h)]
    ring

/-- Equality of the entire multiset of squared modes for every subset
of at most three of the eight labelled sites. -/
theorem small_modes (A : Finset V) (ha : A.card ≤ 3) :
    modes (K true) A = modes (K false) A := by
  obtain ⟨D, hd, h⟩ := switch A ha
  have hs : modeMatrix (K true) A = D * modeMatrix (K false) A * D := by
    rw [modeMatrix, modeMatrix, inverse, inverse]
    simp only [K, submatrix_smul, submatrix_add, submatrix_sub,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, submatrix_one _ Subtype.val_injective, h]
    have dd (X : Matrix ↥A ↥A ℝ) : D * (D * X) = X := by rw [← Matrix.mul_assoc, hd, one_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_sub, sub_mul, mul_add,
      mul_one, one_mul, Matrix.mul_assoc, hd, dd]
  rw [modes, modes, hs, charpoly_mul_comm, ← Matrix.mul_assoc, hd, one_mul]

theorem small_moments (A : Finset V) (ha : A.card ≤ 3) :
    moment₂ (K true) A = moment₂ (K false) A ∧
    moment₃ (K true) A = moment₃ (K false) A := by
  simp only [moment₂, moment₃, small_modes A ha, and_self]

/-- The first two rows and first two columns. -/
def selectFour : Fin 4 → V := ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]

def cut : Finset V := univ.image selectFour

theorem cut_card : cut.card = 4 := by decide

private theorem principal_det (X : M) :
    (X.submatrix (Subtype.val : ↥cut → V) Subtype.val).det =
      (X.submatrix selectFour selectFour).det := by
  let f : Fin 4 → ↥cut := fun i => ⟨selectFour i, mem_image_of_mem _ (mem_univ i)⟩
  have hi : Function.Injective selectFour := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [selectFour]
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h => hi (congrArg Subtype.val h)
    · intro x
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
      exact ⟨i, Subtype.ext hi⟩
  exact (det_submatrix_equiv_self (Equiv.ofBijective f hf)
    (X.submatrix (Subtype.val : ↥cut → V) Subtype.val)).symm

private theorem four_det (b : Bool) (s : ℝ) :
    ((1 + s • P b).submatrix selectFour selectFour).det =
      if b then 1 - 4*s^2 else (1 - 2*s^2)^2 := by
  rw [det_succ_row_zero, Fin.sum_univ_four]
  simp only [det_fin_three, submatrix_apply]
  cases b <;> norm_num [H, P, selectFour, Matrix.one_apply, Fin.succAbove] <;> ring

theorem mode_det (b : Bool) :
    (modeMatrix (K b) cut).det =
      if b then (4/3 : ℝ)^2 else (49/36 : ℝ)^2 := by
  rw [modeMatrix, det_mul, inverse, principal_det, principal_det, submatrix_smul,
    Pi.smul_apply, Pi.smul_apply, det_smul, K, sub_eq_add_neg (1 : M), ← neg_smul,
    four_det, four_det]
  cases b <;> norm_num

private theorem purity (b : Bool) :
    moment₂ (K b) cut = (Real.sqrt (modeMatrix (K b) cut).det)⁻¹ := by
  have hs := modes_spec (positive b) cut
  simp only [moment₂, one_div, Multiset.prod_map_inv]
  congr 1
  have hnonneg : 0 ≤ ((modes (K b) cut).map Real.sqrt).prod := by
    apply Multiset.prod_nonneg
    intro x hx
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
    exact Real.sqrt_nonneg _
  rw [← Real.sqrt_sq hnonneg, ← Multiset.prod_map_pow,
    det_eq_prod_roots_charpoly_of_splits hs.1]
  have he : ((modes (K b) cut).map (fun y => Real.sqrt y ^ 2)) =
      (modes (K b) cut).map id :=
    Multiset.map_congr rfl (fun y hy => Real.sq_sqrt (hs.2 y hy).le)
  rw [he, Multiset.map_id]
  rfl

theorem four_purities :
    moment₂ (K false) cut = 36/49 ∧ moment₂ (K true) cut = 3/4 := by
  rw [purity, purity, mode_det, mode_det, ite_eq_right (by decide),
    ite_eq_left (by decide)]
  rw [Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
  norm_num

theorem counterexample :
    (K false).PosDef ∧ (K true).PosDef ∧
    (∀ i, K false i i = 1 ∧ K true i i = 1) ∧
    (∀ A : Finset V, A.card ≤ 3 → modes (K false) A = modes (K true) A) ∧
    cut.card = 4 ∧ moment₂ (K false) cut ≠ moment₂ (K true) cut := by
  refine ⟨positive false, positive true, fun i => ⟨unit_diag _ i, unit_diag _ i⟩,
    fun A h => (small_modes A h).symm, cut_card, ?_⟩
  rw [four_purities.1, four_purities.2]
  norm_num

end HadamardExample
end

#print axioms HadamardExample.small_modes
#print axioms HadamardExample.small_moments
#print axioms HadamardExample.four_purities
#print axioms HadamardExample.counterexample
