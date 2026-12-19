import Q484.CrystalFull.LiftSingle

namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull IsLocalRing

theorem firstDeuringRealVeluMarkedSS23 {k : Type*} [Field k] [DecidableEq k]
    {S D Y : WeierstrassCurve k} [S.IsElliptic] [D.IsElliptic] [Y.IsElliptic]
    (hd : S = D) (f : D.toAffine.Point ≃+ Y.toAffine.Point)
    (ss : ∀ P : Y.toAffine.Point, (3 : ℕ) • P = 0 → P = 0) :
    ∀ P : S.toAffine.Point, (3 : ℕ) • P = 0 → P = 0 := by
  subst S
  intro P hp
  apply f.injective
  rw [map_zero]
  apply ss
  rw [← map_nsmul, hp, map_zero]

theorem firstDeuringRealVeluMarkedReductionSS23
    {K k : Type*} [Field K] [DecidableEq K] [Field k]
    {B : ValuationSubring K} [DecidableEq (ResidueField B)]
    {V : WeierstrassCurve k} {T : Bool × Bool → MvPolynomial Bool k}
    (m : MarkedReduction B V T) :
    letI := m.goodTarget
    letI := m.good
    (∀ P : m.target.toAffine.Point, (3 : ℕ) • P = 0 → P = 0) →
      ∀ P : (m.model.map (residue B)).toAffine.Point, (3 : ℕ) • P = 0 → P = 0 := by
  letI := m.goodSpecial
  letI := m.goodTarget
  letI := m.good
  exact firstDeuringRealVeluMarkedSS23 m.hd m.marking

#print axioms firstDeuringRealVeluMarkedSS23
#print axioms firstDeuringRealVeluMarkedReductionSS23
end Q484.Crystal.NeroFirstCopy
