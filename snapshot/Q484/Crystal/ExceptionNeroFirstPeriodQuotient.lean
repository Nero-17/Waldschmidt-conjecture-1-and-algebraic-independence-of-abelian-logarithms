import Q484.MixedSlots.ThreeShiftLattice
import Q484.Crystal.ExceptionNeroFirstIsogeny

namespace Q484.Crystal.NeroFirstCopy
open Q484.JointCrystal Q484.Height Q484.MixedSlots WeierstrassCurve.Affine
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

/-- The actual quotient kernel and every finite Betti realization use the same
target curve and the integral matrix fixed by its period basis. -/
theorem firstPeriodQuotient {K L I : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ]
    {E : I → WeierstrassCurve.Affine K} {F : I × Fin 4 → WeierstrassCurve.Affine K}
    (d : ∀ i, CurveBetti (E i) L) (t : ∀ l, CurveBetti (F l) L)
    (q : ∀ l : I × Fin 4, Point ((E l.1).baseChange L) →+ Point ((F l).baseChange L))
    (Q : ∀ l : I × Fin 4, Point (((E l.1).baseChange L).baseChange ℂ) →+
      Point (((F l).baseChange L).baseChange ℂ))
    (α : I × Fin 4 → ℂ) (R : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℤ)
    (compat : ∀ l x, complexPointEmbedding (F l) L (q l x) =
      Q l (complexPointEmbedding (E l.1) L x))
    (natural : ∀ l z, Q l ((d l.1).exp z) = (t l).exp (α l * z))
    (period : ∀ l x y, α l * (d l.1).Λ (x,y) =
      (t l).Λ (R l 0 0*x + R l 0 1*y,R l 1 0*x + R l 1 1*y)) :
    ∀ l : I × Fin 4,
      (∀ z, (d l.1).exp z ∈ (Q l).ker ↔ α l * z ∈ Set.range (t l).Λ) ∧
      (∀ (N : ℕ) (hn : N ≠ 0), threeBettiMatrix (d l.1) (t l) N hn (q l) =
        (R l).map (Int.castRingHom (ZMod N))) := by
  intro l
  constructor
  · intro z
    change Q l ((d l.1).exp z) = 0 ↔ ∃ v, (t l).Λ v = α l * z
    rw [natural]
    exact (t l).exactness _
  · intro N hn
    refine three_betti_lattice (d l.1) (t l) (q l) (α l) (R l) ?_ (period l) N hn
    intro x z hx
    rw [compat,hx,natural]

#print axioms firstPeriodQuotient
end Q484.Crystal.NeroFirstCopy
