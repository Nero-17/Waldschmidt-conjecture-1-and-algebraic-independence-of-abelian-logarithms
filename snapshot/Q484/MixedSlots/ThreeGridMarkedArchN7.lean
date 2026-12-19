import Q484.MixedSlots.ThreeGridMarkedTripleReadN7

namespace Q484.ChartPhysical
open Q484.Crystal WeierstrassCurve.Affine
open scoped PeriodPair

theorem threeGridMarkedArchN7 {F : Type} [Field F] [DecidableEq F] [DecidableEq ℂ]
    (E : WeierstrassCurve F) (φ : F →+* ℂ) (L : PeriodPair)
    (π : ℂ →+ (E.map φ).toAffine.Point)
    (ker : ∀ u, π u = 0 ↔ u ∈ L.lattice)
    (coord : ∀ u ∉ L.lattice,
      ℘[L] u = affineCoords (E.map φ).toAffine (π u) false + (E.map φ).b₂/12 ∧
      ℘'[L] u = 2*affineCoords (E.map φ).toAffine (π u) true +
        (E.map φ).a₁*affineCoords (E.map φ).toAffine (π u) false + (E.map φ).a₃)
    (r : E.toAffine.Point →+ (E.map φ).toAffine.Point)
    (xy : ∀ R, R ≠ 0 → ∀ a, affineCoords (E.map φ).toAffine (r R) a =
      φ (affineCoords E.toAffine R a))
    (P Q : E.toAffine.Point) (N : ℕ) (η : L.lattice.toAddSubgroup →+ ℂ)
    (b c : ℂ) (hq : π b = r Q) (hNb : N • π b ≠ 0)
    (T B : Fin 3 → F) (price : ℝ)
    (good : ∀ z : ℂ, π z = r P → ∀ v : L.lattice.toAddSubgroup, v.val = N • z →
      ∀ j : Fin 3, ‖(![η v / (N : ℂ) + c - tracePeriodZeta L (z+b),
        ℘[L] (z+b), ℘'[L] (z+b)] : Fin 3 → ℂ) j‖ ≤ price * (N : ℝ)^3)
    (z : ℂ) (v : L.lattice.toAddSubgroup) (hp : π z = r P) (hv : v.val = N • z)
    (hn : r P ≠ 0)
    (ht : ∀ j, φ (T j) = ![η v / (N : ℂ) - tracePeriodZeta L z, ℘[L] z, ℘'[L] z] j)
    (hb : ∀ j, φ (B j) = ![c - tracePeriodZeta L b, ℘[L] b, ℘'[L] b] j) :
    ∀ l : Fin 3, ‖φ (threeGridMarkedValueN7 E P Q T B l)‖ ≤ price * (N : ℝ)^3 := by
  have hz : z ∉ L.lattice := fun h => hn (hp.symm.trans ((ker z).mpr h))
  have read := threeGridMarkedTripleReadN7 E φ L π ker coord r xy P Q N η v z b c
    hz hv hNb hp hq T B ht hb
  have bound (j : Fin 3) :
      ‖φ (threeGridMarkedValueN7 E P Q T B ((![2,0,1] : Fin 3 → Fin 3) j))‖ ≤
        price * (N : ℝ)^3 := by
    rw [read j]
    exact good z hp v hv j
  intro l
  fin_cases l
  · exact bound 1
  · exact bound 2
  · exact bound 0

#print axioms threeGridMarkedArchN7
end Q484.ChartPhysical
