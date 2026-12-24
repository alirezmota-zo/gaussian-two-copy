import SignedAttainment
import SignedDistance
import Mathlib
namespace SignedFiber
open Matrix Filter Topology
open scoped Topology
noncomputable section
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


private def logObjective (σ W K : Matrix ι ι ℝ) : ℝ :=
  Real.log K.det + ∑ a, ∑ b, W a b * Real.log (σ a b*K a b)

private lemma exp_logObjective {σ : Matrix ι ι ℝ} (hp : K.PosDef)
    (hw : ∀ a b, 0≤W a b) (hn : ∀ a b, 0<W a b → 0<σ a b*K a b) :
    Real.exp (logObjective σ W K)=objective σ W K := by
  unfold logObjective objective
  rw [Real.exp_add,Real.exp_log hp.det_pos,Real.exp_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro b _
  rcases (hw a b).eq_or_lt with hz|hpos
  · simp [← hz]
  rw [Real.rpow_def_of_pos (hn a b hpos),mul_comm]

private lemma logObjective_deriv {σ : Matrix ι ι ℝ} (hp : K.PosDef)
    (hw : ∀ a b, 0≤W a b) (hn : ∀ a b, 0<W a b → 0<σ a b*K a b)
    (i j : ι) :
    HasDerivAt (fun t : ℝ => logObjective σ W (K+t • edge i j))
      (2*K⁻¹ i j+∑ a, ∑ b, (W a b/K a b)*edge i j a b) 0 := by
  unfold logObjective
  apply HasDerivAt.add (edge_logdet_deriv hp i j)
  apply HasDerivAt.fun_sum
  intro a _
  apply HasDerivAt.fun_sum
  intro b _
  rcases (hw a b).eq_or_lt with hz|hpos
  · simp [← hz,hasDerivAt_const]
  have hp0 := hn a b hpos
  have hsn : σ a b≠0 := (mul_ne_zero_iff.mp hp0.ne').1
  have hkn : K a b≠0 := (mul_ne_zero_iff.mp hp0.ne').2
  have h0 := (((hasDerivAt_id' (0:ℝ)).mul_const (edge i j a b)).const_add (K a b)).const_mul (σ a b)
  have hlog := h0.log (by simpa using hp0.ne')
  convert hlog.const_mul (W a b) using 1
  · funext t
    simp [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  · simp only [zero_mul,add_zero]
    field_simp

private lemma edge_pairing (c : ι → ι → ℝ) (i j : ι) :
    (∑ a, ∑ b, c a b * edge i j a b) = c i j + c j i := by
  simp [edge,single_apply,ite_and,mul_add,mul_ite,Finset.sum_add_distrib]

private lemma signed_deriv {σ : Matrix ι ι ℝ} (hp : K.PosDef)
    (hs : W.IsSymm) (hw : ∀ a b, 0≤W a b)
    (hn : ∀ a b, 0<W a b → 0<σ a b*K a b) (i j : ι) :
    HasDerivAt (fun t : ℝ => logObjective σ W (K+t • (σ i j • edge i j)))
       ((2*K⁻¹ i j+2*(W i j/K i j))*σ i j) 0 := by
  have h := logObjective_deriv hp hw hn i j
  rw [edge_pairing (fun a b => W a b/K a b),hs.apply i j,hp.isHermitian.isSymm.apply i j,← two_mul] at h
  have h0 : HasDerivAt (fun t : ℝ => logObjective σ W (K+t • edge i j))
      (2*K⁻¹ i j+2*(W i j/K i j)) (0*σ i j) := by simpa using h
  have h' := h0.comp 0 ((hasDerivAt_id' (0:ℝ)).mul_const (σ i j))
  simpa only [Function.comp_def,zero_mul,smul_smul,one_mul] using h'

omit [Fintype ι] in
private lemma update_magnitude (σ : Matrix ι ι ℝ)
    (hs : σ.IsSymm) (hsq : ∀ i j, i≠j → σ i j*σ i j=1)
    {i j : ι} (hij : i≠j) (a b : ι) (t : ℝ) :
    σ a b*(K+t • (σ i j • edge i j)) a b = σ a b*K a b+
      (if (i=a∧j=b)∨(j=a∧i=b) then t else 0) := by
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,edge,Matrix.single_apply,
    mul_add]
  by_cases hia : i=a <;> by_cases hjb : j=b <;>
    by_cases hja : j=a <;> by_cases hib : i=b <;> simp_all
  · subst a; subst b
    calc
      σ i j * (t * σ i j) = t*(σ i j*σ i j) := by ring
      _ = t := by rw [hsq i j hij,mul_one]
  · subst a; subst b
    rw [hs.apply i j]
    calc
      σ i j * (t * σ i j) = t*(σ i j*σ i j) := by ring
      _ = t := by rw [hsq i j hij,mul_one]

omit [DecidableEq ι] in
private lemma eventually_active (σ : Matrix ι ι ℝ) (D : Matrix ι ι ℝ)
    (hn : ∀ a b, 0<W a b → 0<σ a b*K a b) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ a b, 0<W a b → 0<σ a b*(K+t • D) a b := by
  apply eventually_all.mpr
  intro a
  apply eventually_all.mpr
  intro b
  by_cases h : 0<W a b
  · have hcont : ContinuousAt (fun t : ℝ => σ a b*(K a b+t*D a b)) 0 :=
      continuousAt_const.mul (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
    have hh := continuousAt_const.eventually_lt hcont (by simpa using hn a b h)
    filter_upwards [hh] with t ht _
    exact ht
  · exact Eventually.of_forall (fun _ hh => (h hh).elim)

omit [Fintype ι] in
private lemma feasible_update {σ : Matrix ι ι ℝ}
    (hs : σ.IsSymm) (hsq : ∀ i j, i≠j → σ i j*σ i j=1)
    (hm : K∈feasible σ) {i j : ι} (hij : i≠j) (t : ℝ)
    (hp : (K+t • (σ i j • edge i j)).PosDef)
    (ht : 0≤σ i j*K i j+t) :
    K+t • (σ i j • edge i j)∈feasible σ := by
  refine ⟨hp.posSemidef,fun a => ?_,fun a b hab => ?_⟩
  · simp [hm.2.1 a,edge_diag hij]
  · rw [update_magnitude σ hs hsq hij]
    split
    · rename_i h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ht
      · simpa [hs.apply i j,hm.1.isHermitian.isSymm.apply i j] using ht
    · simpa using hm.2.2 a b hab

private lemma local_max_right {σ : Matrix ι ι ℝ}
    (hs : σ.IsSymm) (hsq : ∀ i j, i≠j → σ i j*σ i j=1)
    (hw : ∀ i j, 0≤W i j) (hm : K∈feasible σ) (hp : K.PosDef)
    (hmax : IsMaxOn (objective σ W) (feasible σ) K)
    (hn : ∀ a b, 0<W a b → 0<σ a b*K a b)
    {i j : ι} (hij : i≠j) :
    IsLocalMaxOn (fun t : ℝ => logObjective σ W (K+t • (σ i j • edge i j))) (Set.Ici 0) 0 := by
  filter_upwards [
    (GaussianLoops.eventually_posDef_add_smul hp ((edge_symm i j).smul (σ i j))).filter_mono nhdsWithin_le_nhds,
    (eventually_active σ (σ i j • edge i j) hn).filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[Set.Ici 0] 0, t∈Set.Ici 0)] with t ht htn ht0
  have hfeas := feasible_update hs hsq hm hij t ht (add_nonneg (hm.2.2 i j hij) ht0)
  have hh : objective σ W (K+t • (σ i j • edge i j))≤objective σ W K := hmax hfeas
  rw [← exp_logObjective ht hw htn,← exp_logObjective hp hw hn,Real.exp_le_exp] at hh
  simpa using hh

private lemma local_max_interior {σ : Matrix ι ι ℝ}
    (hs : σ.IsSymm) (hsq : ∀ i j, i≠j → σ i j*σ i j=1)
    (hw : ∀ i j, 0≤W i j) (hm : K∈feasible σ) (hp : K.PosDef)
    (hmax : IsMaxOn (objective σ W) (feasible σ) K)
    (hn : ∀ a b, 0<W a b → 0<σ a b*K a b)
    {i j : ι} (hij : i≠j) (ha : 0<σ i j*K i j) :
    IsLocalMax (fun t : ℝ => logObjective σ W (K+t • (σ i j • edge i j))) 0 := by
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0<σ i j*K i j+t :=
    continuousAt_const.eventually_lt (continuousAt_const.add continuousAt_id) (by simpa using ha)
  filter_upwards [GaussianLoops.eventually_posDef_add_smul hp ((edge_symm i j).smul (σ i j)),
    eventually_active σ (σ i j • edge i j) hn,hpos] with t ht htn ht0
  have hfeas := feasible_update hs hsq hm hij t ht ht0.le
  have hh : objective σ W (K+t • (σ i j • edge i j))≤objective σ W K := hmax hfeas
  rw [← exp_logObjective ht hw htn,← exp_logObjective hp hw hn,Real.exp_le_exp] at hh
  simpa using hh

private lemma right_derivative_nonpos {f : ℝ→ℝ} {d : ℝ}
    (hmax : IsLocalMaxOn f (Set.Ici 0) 0) (hd : HasDerivAt f d 0) : d≤0 := by
  have hc : (1:ℝ)∈posTangentConeAt (Set.Ici (0:ℝ)) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [segment_eq_uIcc,zero_add,Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    exact Set.Icc_subset_Ici_self
  simpa using hmax.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt hc

theorem actual_signed_stationary {σ : Matrix ι ι ℝ} (hs : σ.IsSymm)
    (hsq : ∀ i j, i≠j → σ i j*σ i j=1)
    (hW : W.IsSymm) (hw : ∀ i j, 0≤W i j)
    (hm : K∈feasible σ) (hp : K.PosDef)
    (hmax : IsMaxOn (objective σ W) (feasible σ) K)
    (hn : ∀ a b, 0<W a b → 0<σ a b*K a b) :
    ∀ i j, i≠j → (-K i j*K⁻¹ i j=W i j ∧ 0≤ -(σ i j*K⁻¹ i j)) := by
  intro i j hij
  have hder := signed_deriv hp hW hw hn i j
  have ha := hm.2.2 i j hij
  rcases ha.eq_or_lt with hz|hpos
  · have hsn : σ i j≠0 := by
      intro h
      have hh := hsq i j hij
      rw [h,zero_mul] at hh
      norm_num at hh
    have hkz : K i j=0 := (mul_eq_zero.mp hz.symm).resolve_left hsn
    have hWz : W i j=0 := by
      by_contra h
      have hpos := hn i j (lt_of_le_of_ne (hw i j) (Ne.symm h))
      linarith
    have h := right_derivative_nonpos (local_max_right hs hsq hw hm hp hmax hn hij) hder
    rw [hWz,zero_div,mul_zero,add_zero] at h
    refine ⟨by simp [hkz,hWz],?_⟩
    nlinarith
  · have hstat := (local_max_interior hs hsq hw hm hp hmax hn hij hpos).hasDerivAt_eq_zero hder
    have hsn : σ i j≠0 := (mul_ne_zero_iff.mp hpos.ne').1
    have hkn : K i j≠0 := (mul_ne_zero_iff.mp hpos.ne').2
    have h := (mul_eq_zero.mp hstat).resolve_right hsn
    field_simp at h
    have he : -K i j*K⁻¹ i j=W i j := by linarith
    refine ⟨he,?_⟩
    have hprod : (σ i j*K i j)*(-(σ i j*K⁻¹ i j))=W i j := by
      calc
        _ = (σ i j*σ i j)*(-K i j*K⁻¹ i j) := by ring
        _ = _ := by rw [hsq i j hij,one_mul,he]
    exact nonneg_of_mul_nonneg_right (hprod ▸ hw i j) hpos

theorem actual_signed_chamber_unique_realization (σ W : Matrix ι ι ℝ)
    (hs : σ.IsSymm) (hsq : ∀ i j, i≠j → σ i j*σ i j=1)
    (hW : W.IsSymm) (hw : ∀ i j, 0≤W i j) (hd : ∀ i, W i i=0) :
    ∃! K : Matrix ι ι ℝ, Compatible σ K ∧ GaussianLoops.interaction K=W := by
  obtain ⟨K,hm,hp,hmax,hn⟩ := positive_maximizer σ W hs hsq hw hd
  have h := actual_signed_stationary hs hsq hW hw hm hp hmax hn
  have hk : Compatible σ K := ⟨hp,hm.2.1,hm.2.2,fun i j hij => (h i j hij).2⟩
  have he : GaussianLoops.interaction K=W := by
    ext i j
    by_cases hij : i=j
    · subst j; simp [GaussianLoops.interaction,hd]
    · simpa only [GaussianLoops.interaction,ite_eq_right hij] using (h i j hij).1
  exact ⟨K,⟨hk,he⟩,fun L hL => actual_signed_unique hsq hL.1 hk (hL.2.trans he.symm)⟩

#print axioms actual_signed_stationary
#print axioms actual_signed_chamber_unique_realization
end
end SignedFiber
