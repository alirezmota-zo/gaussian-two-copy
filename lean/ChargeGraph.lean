import Rigidity
import Charge
import Existence

/-!
# Every nonnegative weighted graph gives exactly one canonical state

All assertions are at the matrix, Gaussian moment and covariance levels.
-/

namespace GaussianLoops
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K L W : Matrix ι ι ℝ}

theorem canonical_graph (hk : Canonical K) :
    (interaction K).IsSymm ∧ (∀ i j, 0 ≤ interaction K i j) ∧
    (∀ i, interaction K i i = 0) := by
  refine ⟨?_, hk.links_nonneg, fun i => by simp [interaction]⟩
  ext i j
  by_cases h : i = j
  · simp [h]
  simp only [Matrix.transpose_apply, interaction, ite_eq_right h, ite_eq_right (Ne.symm h),
    hk.pd.isHermitian.isSymm.apply i j, hk.pd.inv.isHermitian.isSymm.apply i j]

theorem unique_realization (hs : W.IsSymm) (hw : ∀ i j, 0 ≤ W i j)
    (hd : ∀ i, W i i = 0) :
    ∃! K : Matrix ι ι ℝ, Canonical K ∧ interaction K = W := by
  obtain ⟨K, hp, hu, hn, he⟩ := exists_interaction hs hw hd
  have hk : Canonical K := ⟨hp, hu, hn⟩
  exact ⟨K, ⟨hk, he⟩, fun _ h => interaction_injective h.1 hk (h.2.trans he.symm)⟩

/-- The covariance entries of the two-copy observable fix the normalized state. -/
theorem covariance_rigidity (hk : Canonical K) (hl : Canonical L)
    (he : ∀ i j, i ≠ j → chargeCov K i j = chargeCov L i j) :
    K = L :=
  interaction_injective hk hl (interaction_eq_of_charge_cov he)

/-- Every half-Laplacian of a nonnegative weighted graph is realized, uniquely. -/
theorem covariance_bijection (hs : W.IsSymm) (hw : ∀ i j, 0 ≤ W i j)
    (hd : ∀ i, W i i = 0) :
    ∃! K : Matrix ι ι ℝ, Canonical K ∧
      (2 : ℝ) • chargeCov K = diagonal (fun i => ∑ j, W i j) - W := by
  obtain ⟨K, ⟨hk, he⟩, _⟩ := unique_realization hs hw hd
  have hc := charge_cov_laplacian hk.pd
  rw [he] at hc
  refine ⟨K, ⟨hk, hc⟩, ?_⟩
  rintro L ⟨hl, hh⟩
  apply covariance_rigidity hl hk
  intro i j _
  have hr := congrArg (fun A : Matrix ι ι ℝ => A i j) (hh.trans hc.symm)
  simp only [Matrix.smul_apply, smul_eq_mul] at hr
  linarith

/-- The fidelity bound expressed in the measured off-diagonal covariance data. -/
theorem covariance_fidelity (hk : Canonical K) (hl : Canonical L) :
    Real.exp (-(∑ i, ∑ j, if i = j then 0 else
      (Real.sqrt (-2 * chargeCov K i j) - Real.sqrt (-2 * chargeCov L i j))^2) / 8) ≤
      fidelity K L := by
  have h := fidelity_from_moments hk hl
  rw [observed_eq_interaction hk.pd, observed_eq_interaction hl.pd] at h
  have he : (∑ i, ∑ j, if i = j then 0 else
      (Real.sqrt (-2 * chargeCov K i j) - Real.sqrt (-2 * chargeCov L i j))^2) =
        rootDistanceSq (interaction K) (interaction L) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h' : i = j
    · simp [h', interaction]
    rw [ite_eq_right h', charge_cov_offdiag K h', charge_cov_offdiag L h']
    ring_nf
  rwa [he]

end GaussianLoops

#print axioms GaussianLoops.canonical_graph
#print axioms GaussianLoops.unique_realization
#print axioms GaussianLoops.covariance_rigidity
#print axioms GaussianLoops.covariance_bijection
#print axioms GaussianLoops.covariance_fidelity
