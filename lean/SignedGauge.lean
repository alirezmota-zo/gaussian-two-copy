import Mathlib
namespace SignedFiber

/-- Product of two real signs equals one iff they coincide. -/
theorem sign_mul_eq {x y : ℝ} (hx : x*x=1) (hy : y*y=1) (h : x*y=1) :
    x=y := by
  nlinarith

/-- A full four-cycle-sign agreement forces vertex gauge and possible
global reversal. The root and two other distinct vertices suffice; the
four-cycle hypothesis is vacuous in dimension three, as required. -/
theorem four_cycle_gauge {V : Type*} [DecidableEq V]
    (τ : V → V → ℝ) (hτ : ∀ i j, τ i j * τ i j = 1)
    (hs : ∀ i j, τ i j = τ j i)
    (hfour : ∀ i j k l, i≠j → i≠k → i≠l → j≠k → j≠l → k≠l →
      τ i j * τ j k * τ k l * τ l i = 1)
    (o a b : V) (ha : a ≠ o) (hb : b ≠ o) (hab : a ≠ b) :
    ∃ (ε : ℝ) (s : V → ℝ), ε*ε=1 ∧ (∀ i, s i*s i=1) ∧
      ∀ i j, i≠j → τ i j=ε*s i*s j := by
  let n := fun i j => τ o i * τ i j * τ o j
  have hn (i j : V) : n i j*n i j=1 := by
    dsimp [n]
    calc
      _ = (τ o i*τ o i)*(τ i j*τ i j)*(τ o j*τ o j) := by ring
      _ = 1 := by rw [hτ,hτ,hτ]; norm_num
  have hns (i j : V) : n i j=n j i := by
    dsimp [n]
    rw [hs i j]
    ring
  have hstep (i j k : V) (hi : i≠o) (hj : j≠o) (hk : k≠o)
      (hij : i≠j) (hjk : j≠k) : n i j=n j k := by
    by_cases hik : i=k
    · subst k
      exact hns i j
    have h := hfour o i j k hi.symm hj.symm hk.symm hij hik hjk
    have hprod : n i j*n j k=1 := by
      dsimp [n]
      calc
        _ = (τ o i*τ i j*τ j k*τ k o)*(τ o j*τ o j) := by
          rw [hs k o]; ring
        _ = 1 := by rw [h,hτ]; norm_num
    exact sign_mul_eq (hn i j) (hn j k) hprod
  let ε := n a b
  have hε : ε*ε=1 := hn a b
  have hall (i j : V) (hi : i≠o) (hj : j≠o) (hij : i≠j) : n i j=ε := by
    by_cases hja : j=a
    · subst j
      exact hstep i a b hi ha hb hij hab
    exact (hstep i j a hi hj ha hij hja).trans (hstep j a b hj ha hb hja hab)
  let s := fun i => if i=o then (1:ℝ) else ε*τ o i
  refine ⟨ε,s,hε,?_ ,?_⟩
  · intro i
    by_cases hi : i=o
    · simp [s,hi]
    · simp only [s,ite_eq_right hi]
      calc
        _ = (ε*ε)*(τ o i*τ o i) := by ring
        _ = 1 := by rw [hε,hτ]; norm_num
  · intro i j hij
    by_cases hi : i=o
    · subst i
      simp only [s,ite_eq_left rfl,ite_eq_right hij.symm]
      calc
        _ = (ε*ε)*τ o j := by rw [hε,one_mul]
        _ = _ := by ring
    · by_cases hj : j=o
      · subst j
        simp only [s,ite_eq_right hi,ite_eq_left rfl,mul_one]
        rw [hs i o]
        calc
          _ = (ε*ε)*τ o i := by rw [hε,one_mul]
          _ = _ := by ring
      have hh := hall i j hi hj hij
      have hrec : τ i j = ε*τ o i*τ o j := by
        calc
          τ i j = n i j*τ o i*τ o j := by
            dsimp [n]
            calc
              _ = τ i j*((τ o i*τ o i)*(τ o j*τ o j)) := by rw [hτ,hτ]; ring
              _ = _ := by ring
          _ = _ := by rw [hh]
      simp only [s,ite_eq_right hi,ite_eq_right hj]
      rw [hrec]
      calc
        _ = (ε*ε)*(ε*τ o i*τ o j) := by rw [hε,one_mul]
        _ = _ := by ring

/-- The exact four-site coefficient difference compared with its
two positive diagonal products factors through the four-cycle sign. -/
theorem cross_minor_sign_factor (a b c d e f g h : ℝ) :
    (a*e)*(d*h)+(b*f)*(c*g)-(a*d-b*c)*(e*h-f*g)
      = a*d*f*g+b*c*e*h := by ring

/-- Signed pointwise stability identity, independent of any matrix sign
pattern as long as the two primal and dual magnitudes are nonnegative. -/
theorem signed_square (a b g j : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hj : 0 ≤ j) :
    (Real.sqrt (a*g)-Real.sqrt (b*j))^2 -
      (Real.sqrt (a*j)-Real.sqrt (b*g))^2 = (a-b)*(g-j) := by
  rw [Real.sqrt_mul ha,Real.sqrt_mul hb,Real.sqrt_mul ha,Real.sqrt_mul hb]
  nlinarith [Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt hg,Real.sq_sqrt hj,
    congrArg (fun z : ℝ => z*(Real.sqrt g)^2) (Real.sq_sqrt ha),
    congrArg (fun z : ℝ => z*(Real.sqrt j)^2) (Real.sq_sqrt hb),
    congrArg (fun z : ℝ => z*(Real.sqrt j)^2) (Real.sq_sqrt ha),
    congrArg (fun z : ℝ => z*(Real.sqrt g)^2) (Real.sq_sqrt hb),
    congrArg (fun z : ℝ => z*a) (Real.sq_sqrt hg),
    congrArg (fun z : ℝ => z*b) (Real.sq_sqrt hj),
    congrArg (fun z : ℝ => z*a) (Real.sq_sqrt hj),
    congrArg (fun z : ℝ => z*b) (Real.sq_sqrt hg)]

#print axioms four_cycle_gauge
#print axioms cross_minor_sign_factor
#print axioms signed_square
end SignedFiber
