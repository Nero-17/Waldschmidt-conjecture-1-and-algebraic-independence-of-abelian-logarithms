import Q484.Crystal.ExceptionNeroFirstPeriodKill
namespace Q484.Crystal.NeroFirstCopy
open Q484.JointCrystal Q484.Height WeierstrassCurve.Affine
set_option maxHeartbeats 1800000
theorem firstPeriodDegreeNative {K L I : Type} [Field K] [Field L] [Algebra K L]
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
      (t l).Λ (R l 0 0*x + R l 0 1*y,R l 1 0*x + R l 1 1*y))
    (degree : ∀ l, Nat.card (q l).ker = firstDenominator l.2 ^ 2)
    (source : ∀ i, 0 < ((d i).Λ (1,0) / (d i).Λ (0,1)).im)
    (target : ∀ l, 0 < ((t l).Λ (1,0) / (t l).Λ (0,1)).im) :
    ∀ l, (R l).det = (firstDenominator l.2 : ℤ)^2 := by
  refine firstPeriodDegreeFamily d t q Q α R compat natural period ?_ degree source target
  intro l y hy
  have hp : 0 < Nat.card (q l).ker := by
    rw [degree]
    exact pow_pos (Nat.pos_of_ne_zero (firstDenominator_ne l.2)) _
  rw [← degree l]
  exact firstPeriodKill (d l.1) (t l) (q l) (Q l) (compat l) (α l) (natural l)
    (R l) (period l) hp y hy

#print axioms firstPeriodDegreeNative
end Q484.Crystal.NeroFirstCopy
