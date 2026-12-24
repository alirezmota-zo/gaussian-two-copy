import SignedDistance
namespace SignedFiber
open Matrix GaussianLoops
noncomputable section
/-- Choose a compatible sign by the primal, then opposite dual sign
when the primal vanishes. -/
def chooseSign (x y : ℝ) : ℝ :=
  if 0<x then 1 else if x<0 then -1 else if 0<y then -1 else 1

theorem chooseSign_square (x y : ℝ) : chooseSign x y*chooseSign x y=1 := by
  unfold chooseSign
  split_ifs <;> norm_num

theorem chooseSign_compatible (x y : ℝ) (h : 0 ≤  -x*y) :
    0 ≤  chooseSign x y*x ∧ 0 ≤  -(chooseSign x y*y) := by
  unfold chooseSign
  split_ifs with h1 h2 h3
  · have hy : y ≤ 0 := nonpos_of_mul_nonneg_right h (neg_lt_zero.mpr h1)
    simp [h1.le,neg_nonneg.mpr hy]
  · have hy : 0 ≤ y := nonneg_of_mul_nonneg_right h (neg_pos.mpr h2)
    simp [neg_nonneg.mpr h2.le,hy]
  · have hx : x=0 := le_antisymm (le_of_not_gt h1) (le_of_not_gt h2)
    simp [hx,h3.le]
  · have hx : x=0 := le_antisymm (le_of_not_gt h1) (le_of_not_gt h2)
    simp [hx,neg_nonneg.mpr (le_of_not_gt h3)]

/-- Every actual normalized SPD precision with nonnegative interaction
belongs to at least one weak signed-compatible branch. -/
theorem actual_fiber_has_sign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (hp : K.PosDef) (hd : ∀ i,K i i=1)
    (hW : ∀ i j, i≠j → 0 ≤ interaction K i j) :
    ∃ σ : Matrix ι ι ℝ, σ.IsSymm ∧ (∀ i j, i≠j → σ i j*σ i j=1) ∧
      Compatible σ K := by
  let σ : Matrix ι ι ℝ := Matrix.of (fun i j => chooseSign (K i j) (K⁻¹ i j))
  have hs : σ.IsSymm := by
    ext i j
    change chooseSign (K j i) (K⁻¹ j i)=chooseSign (K i j) (K⁻¹ i j)
    rw [hp.isHermitian.isSymm.apply i j,hp.inv.isHermitian.isSymm.apply i j]
  refine ⟨σ,hs,fun i j _ => chooseSign_square _ _,hp,hd,?_ ,?_⟩
  · intro i j hij
    have h := hW i j hij
    rw [interaction,ite_eq_right hij] at h
    exact (chooseSign_compatible _ _ h).1
  · intro i j hij
    have h := hW i j hij
    rw [interaction,ite_eq_right hij] at h
    exact (chooseSign_compatible _ _ h).2

/-- At a single edge, the weak chamber sign is unique except when
both the precision and the inverse entry vanish. -/
theorem edge_sign_unique_or_zero (x y s t : ℝ)
    (hs : s*s=1) (ht : t*t=1)
    (h1 : 0 ≤ s*x) (h2 : 0 ≤  -(s*y)) (h3 : 0 ≤ t*x) (h4 : 0 ≤  -(t*y)) :
    s=t ∨ (x=0 ∧ y=0) := by
  by_cases h : s=t
  · exact Or.inl h
  right
  have hsum : s+t=0 := by
    have hh : (s-t)*(s+t)=0 := by nlinarith
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr h)
  have hsn : s≠0 := by intro h0; rw [h0,zero_mul] at hs; norm_num at hs
  have ht' : t= -s := by linarith
  rw [ht'] at h3 h4
  have hx : s*x=0 := by linarith [show (-s)*x= -(s*x) by ring]
  have hy : s*y=0 := by linarith [show -((-s)*y)=s*y by ring]
  exact ⟨(mul_eq_zero.mp hx).resolve_left hsn,(mul_eq_zero.mp hy).resolve_left hsn⟩

#print axioms actual_fiber_has_sign
#print axioms edge_sign_unique_or_zero
end
end SignedFiber
