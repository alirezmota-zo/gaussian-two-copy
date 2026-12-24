import Mathlib
namespace SignedFiber
open Finset
/-- Abstract free-coordinate parametrization: after fixing the star and
one interior edge, the remaining edge signs are arbitrary Booleans. -/
def fixedSignEquiv {E : Type*} [DecidableEq E] (fixed : Finset E) :
    {f : E → Bool // ∀ i ∈ fixed, f i=true} ≃ ({i : E // i ∉ fixed} → Bool) where
  toFun f i := f.1 i.1
  invFun g := ⟨fun i => if h : i ∈ fixed then true else g ⟨i,h⟩,
    by intro i hi; simp [hi]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ fixed <;> simp [hi,f.property]
  right_inv g := by
    funext i
    simp [i.property]

/-- Exact cardinality of the fixed-coordinate real-sign model after
identifying signs with Booleans. -/
theorem fixed_sign_card {E : Type*} [Fintype E] [DecidableEq E] (fixed : Finset E) :
    Nat.card {f : E → Bool // ∀ i ∈ fixed, f i=true} =
      2 ^ (Fintype.card E-fixed.card) := by
  rw [Nat.card_congr (fixedSignEquiv fixed),Nat.card_eq_fintype_card,Fintype.card_fun,
    Fintype.card_bool]
  congr 1
  simp

#print axioms fixed_sign_card
end SignedFiber
