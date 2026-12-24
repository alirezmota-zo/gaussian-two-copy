import Mathlib
namespace SignedFiber
/-- Actual off-diagonal equations of R_i diag(a,b) R_j^T:
distinct singular magnitudes force matching axis permutations. -/
theorem rotation_distinct_axes (a b c s u v : ℝ)
    (hcs : c*c+s*s=1) (huv : u*u+v*v=1)
    (hneq : a*a≠b*b)
    (h1 : a*c*v-b*s*u=0) (h2 : a*s*u-b*c*v=0) :
    (s=0 ∧ v=0) ∨ (c=0 ∧ u=0) := by
  have hx : c*v=0 := by
    apply (mul_eq_zero.mp (show (a*a-b*b)*(c*v)=0 by
      linear_combination a*h1+b*h2)).resolve_left
    exact sub_ne_zero.mpr hneq
  have hy : s*u=0 := by
    apply (mul_eq_zero.mp (show (a*a-b*b)*(s*u)=0 by
      linear_combination b*h1+a*h2)).resolve_left
    exact sub_ne_zero.mpr hneq
  rcases mul_eq_zero.mp hx with hc|hv
  · have hs : s≠0 := by intro H; simp [hc,H] at hcs
    exact Or.inr ⟨hc,(mul_eq_zero.mp hy).resolve_left hs⟩
  · have hu : u≠0 := by intro H; simp [hv,H] at huv
    exact Or.inl ⟨(mul_eq_zero.mp hy).resolve_right hu,hv⟩

/-- For an equal-magnitude opposite-sign edge, a pinned vertex pins its
neighbor with the same swap parity. -/
theorem rotation_degenerate_propagation (c s u v : ℝ)
    (hcs : c*c+s*s=1) (hzero : c*v+s*u=0)
    (hpin : c=0 ∨ s=0) : (s=0 ∧ v=0) ∨ (c=0 ∧ u=0) := by
  rcases hpin with hc|hs
  · have hsn : s≠0 := by intro H; simp [hc,H] at hcs
    have hz : s*u=0 := by simpa [hc] using hzero
    exact Or.inr ⟨hc,(mul_eq_zero.mp hz).resolve_left hsn⟩
  · have hcn : c≠0 := by intro H; simp [hs,H] at hcs
    have hz : c*v=0 := by simpa [hs] using hzero
    exact Or.inl ⟨hs,(mul_eq_zero.mp hz).resolve_left hcn⟩

/-- An opposite-sign degenerate edge forces each rotation vector to be
the reflected vector of its neighbor times a real sign. -/
theorem reflected_unit_vectors (c s u v : ℝ)
    (hcs : c*c+s*s=1) (huv : u*u+v*v=1) (hz : c*v+s*u=0) :
    ∃ t : ℝ, t*t=1 ∧ u=t*c ∧ v= -t*s := by
  let t := c*u-s*v
  have ht1 : t*c=u := by
    dsimp [t]
    linear_combination u*hcs-s*hz
  have ht2 : -t*s=v := by
    dsimp [t]
    linear_combination v*hcs-c*hz
  refine ⟨t,?_ ,ht1.symm,ht2.symm⟩
  calc
    t*t = (t*c)*(t*c)+(-t*s)*(-t*s) := by
      linear_combination -(t*t)*hcs
    _ = 1 := by rw [ht1,ht2,huv]

/-- Three degenerate adjacent cross-blocks on a triangle force an axis
permutation at the first site; propagation pins the other two. -/
theorem rotation_degenerate_triangle (c s u v x y : ℝ)
    (hcs : c*c+s*s=1) (huv : u*u+v*v=1) (hxy : x*x+y*y=1)
    (h1 : c*v+s*u=0) (h2 : u*y+v*x=0) (h3 : x*s+y*c=0) :
    c=0 ∨ s=0 := by
  obtain ⟨r,hr,hu,hv⟩ := reflected_unit_vectors c s u v hcs huv h1
  obtain ⟨t,ht,hx,hy⟩ := reflected_unit_vectors u v x y huv hxy h2
  rw [hu] at hx
  rw [hv] at hy
  rw [hx,hy] at h3
  have hrn : r≠0 := by intro H; simp [H] at hr
  have htn : t≠0 := by intro H; simp [H] at ht
  have hz : (2*t*r)*(c*s)=0 := by linear_combination h3
  exact mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) htn) hrn))

#print axioms rotation_distinct_axes
#print axioms rotation_degenerate_propagation
#print axioms reflected_unit_vectors
#print axioms rotation_degenerate_triangle
end SignedFiber
