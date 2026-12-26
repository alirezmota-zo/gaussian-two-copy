import Fidelity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Sharpness of the canonical stability constant on two sites,
with parameter u equal to the squared coupling. -/
set_option autoImplicit false
noncomputable section
namespace GaussianLoops
open Matrix Filter Topology

def edgePair (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, -Real.sqrt u; -Real.sqrt u, 1]

theorem edge_canonical {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) : Canonical (edgePair u) := by
  refine ⟨posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · apply IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [edgePair]
  · intro x hx
    have h : 0 < (x 0 - Real.sqrt u * x 1)^2 + (1-u) * (x 1)^2 := by
      by_cases h1 : x 1 = 0
      · have h0 : x 0 ≠ 0 := by
          intro he
          apply hx
          ext i
          fin_cases i <;> simp [he,h1]
        simpa [h1] using sq_pos_of_ne_zero h0
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by linarith) (sq_pos_of_ne_zero h1))
    simp [dotProduct, mulVec, Fin.sum_univ_two, edgePair]
    apply h.trans_eq
    ring_nf
    rw [Real.sq_sqrt hu]
    ring
  · intro i
    fin_cases i <;> rfl
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [edgePair, Real.sqrt_nonneg]

theorem edge_weight {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    interaction (edgePair u) 0 1 = u / (1-u) := by
  have hv : (1-u) ≠ 0 := by linarith
  have hi : (edgePair u)⁻¹ = (1-u)⁻¹ • !![1, Real.sqrt u; Real.sqrt u, 1] := by
    apply inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [edgePair, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> nlinarith [Real.sq_sqrt hu]
  rw [interaction, hi]
  simp [edgePair]
  field_simp
  nlinarith [Real.sq_sqrt hu]

theorem edge_fidelity {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    positionFidelity (edgePair u) 1 = Real.sqrt (1-u) / (1-u/4) := by
  rw [position_eq (edge_canonical hu hu').pd PosDef.one]
  have he : (edgePair u).det = 1-u := by
    simp [det_fin_two, edgePair, Real.mul_self_sqrt hu]
  have hm : ((1/2 : ℝ) • (edgePair u + 1)).det = 1-u/4 := by
    simp [det_fin_two, edgePair]
    nlinarith [Real.sq_sqrt hu]
  rw [fidelity, he, hm, det_one, mul_one]

theorem sharp_edge :
    Tendsto (fun u => -Real.log (positionFidelity (edgePair u) 1) /
          interaction (edgePair u) 0 1) (𝓝[>] 0) (𝓝 (1/4)) := by
  let g : ℝ → ℝ := fun u => Real.log (1-u/4) - Real.log (1-u) / 2
  have h : HasDerivAt g (1/4) 0 := by
    have h₁ := ((hasDerivAt_id' (0:ℝ)).div_const 4).const_sub 1
    have h₂ := (hasDerivAt_id' (0:ℝ)).const_sub 1
    convert (h₁.log (by norm_num)).sub ((h₂.log (by norm_num)).div_const 2) using 1
    norm_num
  have ht := h.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  have hu : Tendsto (fun u : ℝ => 1 - u) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (show Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  have ha := ht.mul hu
  rw [mul_one] at ha
  refine ha.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with u hu hl
  change 0 < u at hu
  change u < 1 at hl
  rw [edge_fidelity hu.le hl, edge_weight hu.le hl, Real.log_div
    (Real.sqrt_ne_zero'.mpr (by linarith)) (by linarith), Real.log_sqrt (by linarith)]
  simp only [g, zero_add, zero_div, sub_zero, Real.log_one, smul_eq_mul]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
  ring

#print axioms edge_canonical
#print axioms edge_weight
#print axioms edge_fidelity
#print axioms sharp_edge
end GaussianLoops
