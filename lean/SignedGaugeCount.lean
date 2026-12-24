import SignedGauge
namespace SignedFiber
/-- The star-positive and distinguished interior-edge-positive gauge
representative is unique. This is the injective part of counting the
normalized sign patterns by their remaining free signs. -/
theorem fixed_gauge_unique {V : Type*} (τ ρ : V → V → ℝ)
    (o a b : V) (ha : a≠o) (hb : b≠o) (hab : a≠b)
    (ht : ∀ i, i≠o → τ o i=1) (hr : ∀ i, i≠o → ρ o i=1)
    (htab : τ a b=1) (hrab : ρ a b=1)
    (ε : ℝ) (s : V → ℝ) (he : ε*ε=1) (hsg : ∀ i, s i*s i=1)
    (hrel : ∀ i j, i≠j → ρ i j=ε*s i*s j*τ i j) :
    ∀ i j, i≠j → ρ i j=τ i j := by
  have hstar (i : V) (hi : i≠o) : s i=ε*s o := by
    have h := hrel o i hi.symm
    rw [ht i hi,hr i hi,mul_one] at h
    have hsq : (ε*s o)*(ε*s o)=1 := by
      calc
        _ = (ε*ε)*(s o*s o) := by ring
        _ = 1 := by rw [he,hsg]; norm_num
    exact sign_mul_eq (hsg i) hsq (by linarith [show s i*(ε*s o)=ε*s o*s i by ring])
  have h := hrel a b hab
  rw [htab,hrab,hstar a ha,hstar b hb,mul_one] at h
  have he1 : ε=1 := by
    calc
      ε = ε*((ε*ε)*(s o*s o)) := by rw [he,hsg]; ring
      _ = ε*(ε*s o)*(ε*s o) := by ring
      _ = 1 := h.symm
  have hsall (i : V) : s i=s o := by
    by_cases hi : i=o
    · rw [hi]
    rw [hstar i hi,he1,one_mul]
  intro i j hij
  rw [hrel i j hij,he1,hsall i,hsall j,one_mul,hsg,one_mul]

/-- On a dense four-site fiber, the exact arithmetic contrast for a
two-positive/two-negative harmonic has the sign of the four-cycle. -/
theorem actual_four_cycle_contrast (a b c d e f g h : ℝ)
    (ha : a*e<0) (hb : b*f<0) (hc : c*g<0) (hd : d*h<0) :
    0 < (a*b*c*d) *
      ((a*e)*(d*h)+(b*f)*(c*g)-(a*d-b*c)*(e*h-f*g)) := by
  rw [cross_minor_sign_factor]
  have han : a≠0 := by intro h0; simp [h0] at ha
  have hbn : b≠0 := by intro h0; simp [h0] at hb
  have hcn : c≠0 := by intro h0; simp [h0] at hc
  have hdn : d≠0 := by intro h0; simp [h0] at hd
  calc
    _ = (a*a)*(d*d)*((b*f)*(c*g))+(b*b)*(c*c)*((a*e)*(d*h)) := by ring
    _ > 0 := add_pos
      (mul_pos (mul_pos (mul_self_pos.mpr han) (mul_self_pos.mpr hdn)) (mul_pos_of_neg_of_neg hb hc))
      (mul_pos (mul_pos (mul_self_pos.mpr hbn) (mul_self_pos.mpr hcn)) (mul_pos_of_neg_of_neg ha hd))

#print axioms fixed_gauge_unique
#print axioms actual_four_cycle_contrast
end SignedFiber
