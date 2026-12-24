import Comparison
import Links
import SignedGauge
namespace SignedFiber
open Matrix Finset GaussianLoops
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Compatible (σ K : Matrix ι ι ℝ) : Prop where
  pd : K.PosDef
  diag : ∀ i, K i i=1
  primal : ∀ i j, i≠j → 0≤σ i j*K i j
  dual : ∀ i j, i≠j → 0≤ -(σ i j*K⁻¹ i j)

def rootDistanceSq (W U : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, (Real.sqrt (W i j)-Real.sqrt (U i j))^2

def remainder (σ K L : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, if i=j then 0 else
    (Real.sqrt ((σ i j*K i j)*(-(σ i j*L⁻¹ i j)))-
      Real.sqrt ((σ i j*L i j)*(-(σ i j*K⁻¹ i j))))^2

/-- Actual matrix distance identity in any common weak sign-compatible
branch; ordered edge sum counts each unordered edge twice. -/
theorem actual_signed_distance_identity {σ K L : Matrix ι ι ℝ}
    (hs : ∀ i j, i≠j → σ i j*σ i j=1)
    (hk : Compatible σ K) (hl : Compatible σ L) :
    rootDistanceSq (interaction K) (interaction L) =
      discrepancy K L+remainder σ K L := by
  unfold rootDistanceSq discrepancy remainder
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.sub_apply,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i=j
  · subst j
    simp [interaction,hk.diag,hl.diag]
  have hu : K⁻¹ j i=K⁻¹ i j := by simpa using hk.pd.inv.isHermitian.apply i j
  have hv : L⁻¹ j i=L⁻¹ i j := by simpa using hl.pd.inv.isHermitian.apply i j
  simp only [interaction,ite_eq_right h,hu,hv]
  have he := signed_square (σ i j*K i j) (σ i j*L i j)
    (-(σ i j*K⁻¹ i j)) (-(σ i j*L⁻¹ i j))
    (hk.primal i j h) (hl.primal i j h) (hk.dual i j h) (hl.dual i j h)
  have hprod (x y : ℝ) : (σ i j*x)*(-(σ i j*y))= -x*y := by
    calc
      _ = -(σ i j*σ i j)*x*y := by ring
      _ = _ := by rw [hs i j h]; ring
  simp_rw [hprod] at he
  have hcross : (σ i j*K i j-σ i j*L i j)*(-(σ i j*K⁻¹ i j)- -(σ i j*L⁻¹ i j)) =
      (K i j-L i j)*(L⁻¹ i j-K⁻¹ i j) := by
    calc
      _ = (σ i j*σ i j)*((K i j-L i j)*(L⁻¹ i j-K⁻¹ i j)) := by ring
      _ = _ := by rw [hs i j h,one_mul]
  rw [hcross] at he
  -- Preserve the cross products in the displayed identity.
  simp_rw [hprod]
  linarith

theorem actual_signed_discrepancy_bound {σ K L : Matrix ι ι ℝ}
    (hs : ∀ i j, i≠j → σ i j*σ i j=1)
    (hk : Compatible σ K) (hl : Compatible σ L) :
    discrepancy K L ≤ rootDistanceSq (interaction K) (interaction L) := by
  rw [actual_signed_distance_identity hs hk hl]
  apply le_add_of_nonneg_right
  unfold remainder
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split <;> positivity

theorem actual_signed_unique {σ K L : Matrix ι ι ℝ}
    (hs : ∀ i j, i≠j → σ i j*σ i j=1)
    (hk : Compatible σ K) (hl : Compatible σ L)
    (he : interaction K=interaction L) :
    K=L := by
  apply eq_of_discrepancy_le hk.pd hl.pd
  simpa [rootDistanceSq,he] using actual_signed_discrepancy_bound hs hk hl

theorem actual_signed_log_fidelity {σ K L : Matrix ι ι ℝ}
    (hs : ∀ i j, i≠j → σ i j*σ i j=1)
    (hk : Compatible σ K) (hl : Compatible σ L) :
    -Real.log (fidelity K L) ≤ rootDistanceSq (interaction K) (interaction L)/8 := by
  linarith [log_fidelity_le hk.pd hl.pd,actual_signed_discrepancy_bound hs hk hl]

#print axioms actual_signed_distance_identity
#print axioms actual_signed_unique
#print axioms actual_signed_log_fidelity
end
end SignedFiber
