import Attainment
import Stationary
import Links

/-!
# Realizing an arbitrary nonnegative interaction

Every nonnegative symmetric weight matrix with zero diagonal is obtained
from a positive definite unit-diagonal precision with nonpositive couplings.
The construction preserves the support, including isolated sites.
-/

namespace GaussianLoops
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}

/-- A maximizer realizes the prescribed interaction and has exactly the
prescribed off-diagonal support. -/
theorem exists_interaction_support (hs : W.IsSymm) (hw : ∀ i j, 0 ≤ W i j)
    (hd : ∀ i, W i i = 0) :
    ∃ K : Matrix ι ι ℝ, K.PosDef ∧ (∀ i, K i i = 1) ∧
      (∀ i j, i ≠ j → K i j ≤ 0) ∧ interaction K = W ∧
      (∀ i j, i ≠ j → (K i j = 0 ↔ W i j = 0)) := by
  obtain ⟨K, hm, hp, hmax, hn⟩ := positive_maximizer hs hw hd
  have he := stationary hs hw hd hm hp hmax hn
  refine ⟨K, hp, hm.2.1, hm.2.2.1, ?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst j
      simp [interaction, hd]
    · simpa only [interaction, ite_eq_right hij] using he i j hij
  · intro i j hij
    refine ⟨fun hk => ?_, hm.2.2.2 i j hij⟩
    rw [← he i j hij, hk, neg_zero, zero_mul]

theorem exists_interaction (hs : W.IsSymm) (hw : ∀ i j, 0 ≤ W i j)
    (hd : ∀ i, W i i = 0) :
    ∃ K : Matrix ι ι ℝ, K.PosDef ∧ (∀ i, K i i = 1) ∧
      (∀ i j, i ≠ j → K i j ≤ 0) ∧ interaction K = W := by
  obtain ⟨K, hp, hdiag, hoff, he, _⟩ := exists_interaction_support hs hw hd
  exact ⟨K, hp, hdiag, hoff, he⟩

theorem exists_precision (hs : W.IsSymm) (hw : ∀ i j, 0 ≤ W i j)
    (hd : ∀ i, W i i = 0) :
    ∃ K : Matrix ι ι ℝ, K.PosDef ∧ (∀ i, K i i = 1) ∧
      (∀ i j, i ≠ j → K i j ≤ 0) ∧
      (∀ i j, i ≠ j → -K i j * K⁻¹ i j = W i j) := by
  obtain ⟨K, hp, hdiag, hoff, he⟩ := exists_interaction hs hw hd
  refine ⟨K, hp, hdiag, hoff, ?_⟩
  intro i j hij
  rw [← he, interaction, ite_eq_right hij]

end GaussianLoops

#print axioms GaussianLoops.exists_interaction_support
#print axioms GaussianLoops.exists_interaction
#print axioms GaussianLoops.exists_precision
