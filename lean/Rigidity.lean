import Comparison
import Marginals

/-!
# Exact distance identity and Gaussian reconstruction from local spectra
-/

noncomputable section
namespace GaussianLoops
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K L : Matrix ι ι ℝ}

/-- The canonical precision matrices after local dilations. -/
structure Canonical (K : Matrix ι ι ℝ) : Prop where
  pd : K.PosDef
  diag : ∀ i, K i i = 1
  off : ∀ i j, i ≠ j → K i j ≤ 0

/-- A real positive definite matrix with nonpositive off-diagonal entries has
nonnegative inverse. Test the column equation against its negative part. -/
theorem Canonical.inv_nonneg (hk : Canonical K) (i j : ι) : 0 ≤ K⁻¹ i j := by
  let x := fun a => K⁻¹ a j
  let p := fun a => max (x a) 0
  let n := fun a => max (-x a) 0
  have hx : x = p - n := by
    ext a
    simp only [Pi.sub_apply, p, n]
    rcases le_total 0 (x a) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hnp : star n ⬝ᵥ K *ᵥ p ≤ 0 := by
    apply sum_nonpos
    intro a _
    simp only [Pi.star_apply, star_trivial, mulVec, dotProduct, Finset.mul_sum]
    apply sum_nonpos
    intro b _
    by_cases he : a = b
    · subst b
      rcases le_total 0 (x a) with h | h
      · rw [show n a = 0 from max_eq_right (neg_nonpos.mpr h), zero_mul]
      · rw [show p a = 0 from max_eq_right h, mul_zero, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
        (mul_nonpos_of_nonpos_of_nonneg (hk.off _ _ he) (le_max_right _ _))
  have hnx : 0 ≤ star n ⬝ᵥ K *ᵥ x := by
    apply sum_nonneg
    intro a _
    simp only [Pi.star_apply, star_trivial]
    apply mul_nonneg (le_max_right _ _)
    change 0 ≤ (K * K⁻¹) a j
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hk.pd.det_pos.ne'), Matrix.one_apply]
    split <;> simp
  have hn : n = 0 := by
    by_contra h
    have hh := hk.pd.dotProduct_mulVec_pos h
    rw [hx, mulVec_sub, dotProduct_sub] at hnx
    linarith
  change 0 ≤ x i
  rw [hx, hn, sub_zero]
  exact le_max_right _ _

theorem Canonical.links_nonneg (hk : Canonical K) (i j : ι) : 0 ≤ interaction K i j := by
  unfold interaction
  split
  · exact le_rfl
  · rename_i h
    exact mul_nonneg (neg_nonneg.mpr (hk.off i j h)) (hk.inv_nonneg i j)

theorem Canonical.support (hk : Canonical K) {i j : ι} (hij : i ≠ j) :
    interaction K i j = 0 ↔ K i j = 0 := by
  rw [interaction, ite_eq_right hij]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  by_contra hne
  have hneg := lt_of_le_of_ne (hk.off i j hij) hne
  have h0 := (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hne)
  have hs : ∑ a, K i a * K⁻¹ a j < 0 := by
    apply Finset.sum_neg'
    · intro a _
      by_cases ha : i = a
      · subst a
        simp [h0]
      exact mul_nonpos_of_nonpos_of_nonneg (hk.off _ _ ha) (hk.inv_nonneg _ _)
    exact ⟨j, mem_univ _, mul_neg_of_neg_of_pos hneg hk.pd.inv.diag_pos⟩
  change (K * K⁻¹) i j < 0 at hs
  rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hk.pd.det_pos.ne'), Matrix.one_apply_ne hij] at hs
  exact lt_irrefl _ hs

/-- The sum is over ordered pairs and counts each undirected edge twice. -/
def rootDistanceSq (W U : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, (Real.sqrt (W i j) - Real.sqrt (U i j))^2

/-- Sum of squares of differences of the cross terms, zero on the diagonal. -/
def remainder (K L : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else
    (Real.sqrt (-K i j * L⁻¹ i j) - Real.sqrt (-L i j * K⁻¹ i j))^2

private lemma balance {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (Real.sqrt (a*c) - Real.sqrt (b*d))^2 =
    (b-a)*(d-c) + (Real.sqrt (a*d) - Real.sqrt (b*c))^2 := by
  rw [sub_sq, sub_sq, Real.sq_sqrt (mul_nonneg ha hc), Real.sq_sqrt (mul_nonneg hb hd),
      Real.sq_sqrt (mul_nonneg ha hd), Real.sq_sqrt (mul_nonneg hb hc),
      Real.sqrt_mul ha, Real.sqrt_mul hb, Real.sqrt_mul ha, Real.sqrt_mul hb]
  ring

/-- The sum of squares of differences of edge amplitudes splits exactly
into the matrix discrepancy and a nonnegative remainder. -/
theorem distance_identity (hk : Canonical K) (hl : Canonical L) :
    rootDistanceSq (interaction K) (interaction L) = discrepancy K L + remainder K L := by
  unfold rootDistanceSq discrepancy remainder
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j
    simp [interaction, hk.diag, hl.diag]
  have hu : K⁻¹ j i = K⁻¹ i j := by simpa using hk.pd.inv.isHermitian.apply i j
  have hv : L⁻¹ j i = L⁻¹ i j := by simpa using hl.pd.inv.isHermitian.apply i j
  simp only [interaction, ite_eq_right h, hu, hv]
  have he := balance (neg_nonneg.mpr (hk.off _ _ h)) (neg_nonneg.mpr (hl.off _ _ h))
    (hk.inv_nonneg i j) (hl.inv_nonneg i j)
  rwa [show -L i j - -K i j = K i j - L i j by ring] at he

theorem discrepancy_le_distance (hk : Canonical K) (hl : Canonical L) :
    discrepancy K L ≤ rootDistanceSq (interaction K) (interaction L) := by
  rw [distance_identity hk hl]
  apply le_add_of_nonneg_right
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split
  · exact le_rfl
  · exact sq_nonneg _

theorem interaction_injective (hk : Canonical K) (hl : Canonical L)
    (he : interaction K = interaction L) : K = L := by
  apply eq_of_discrepancy_le hk.pd hl.pd
  have hh := discrepancy_le_distance hk hl
  simpa [rootDistanceSq, he] using hh

/-- Dimension-free global bound entirely in terms of local spectral data. -/
theorem fidelity_from_moments (hk : Canonical K) (hl : Canonical L) :
    Real.exp (-(rootDistanceSq (observed K) (observed L)) / 8) ≤ fidelity K L := by
  have hp : 0 < fidelity K L :=
    div_pos (Real.sqrt_pos.mpr (mul_pos hk.pd.det_pos hl.pd.det_pos))
      ((hk.pd.add hl.pd).smul (by norm_num : (0:ℝ) < 1/2)).det_pos
  rw [observed_eq_interaction hk.pd, observed_eq_interaction hl.pd, ← Real.le_log_iff_exp_le hp]
  linarith [log_fidelity_le hk.pd hl.pd, discrepancy_le_distance hk hl]

/-- Identical low moments imply identical normalized precisions. -/
theorem local_determines_global (hk : Canonical K) (hl : Canonical L)
    (h₁ : ∀ i, moment₂ K {i} = moment₂ L {i})
    (h₂ : ∀ i j, i ≠ j → moment₂ K {i,j} = moment₂ L {i,j})
    (h₃ : ∀ i j, i ≠ j → moment₃ K {i,j} = moment₃ L {i,j}) :
    K = L :=
  interaction_injective hk hl (observed_injective_data hk.pd hl.pd h₁ h₂ h₃)

end GaussianLoops

#print axioms GaussianLoops.Canonical.support
#print axioms GaussianLoops.distance_identity
#print axioms GaussianLoops.local_determines_global
#print axioms GaussianLoops.fidelity_from_moments
