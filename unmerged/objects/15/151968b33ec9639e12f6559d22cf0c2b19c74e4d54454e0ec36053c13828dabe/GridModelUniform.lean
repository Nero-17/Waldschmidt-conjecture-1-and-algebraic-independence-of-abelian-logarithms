import Q484.HeightFull.GridModelEquiv
import Q484.Crystal.AffineChart
namespace Q484.Height
open WeierstrassCurve.Affine Q484.Crystal
set_option maxHeartbeats 2200000
open scoped Classical
theorem gridModelUniform (E D : WeierstrassCurve.Affine ℂ) [E.IsElliptic] [D.IsElliptic]
    (h1 : D.a₁ = 0) (h2 : D.a₂ = 0) (h3 : D.a₃ = 0)
    (h4 : D.a₄ = -E.c₄/48) (h6 : D.a₆ = -E.c₆/864)
    (Λ : PeriodPair) (u : ℂ →+ D.Point)
    (lat : ∀ z, u z = 0 ↔ z ∈ Λ.lattice) (onto : Function.Surjective u)
    (aff : ∀ z ∉ Λ.lattice, ∃ h, u z =
      Point.some (Λ.weierstrassP z) (Λ.derivWeierstrassP z/2) h) :
    ∃ π : ℂ →+ E.Point, (∀ z, π z = 0 ↔ z ∈ Λ.lattice) ∧
      (∀ z ∉ Λ.lattice,
        Λ.weierstrassP z = affineCoords E (π z) false + E.b₂/12 ∧
        Λ.derivWeierstrassP z = 2*affineCoords E (π z) true +
          E.a₁*affineCoords E (π z) false + E.a₃) ∧ Function.Surjective π := by
  let e := gridModelEquiv E D h1 h2 h3 h4 h6
  refine ⟨e.symm.toAddMonoidHom.comp u,?_,?_,e.symm.surjective.comp onto⟩
  · intro z
    change e.symm (u z) = 0 ↔ _
    rw [map_eq_zero_iff _ e.symm.injective,lat]
  · intro z hz
    obtain ⟨h,eq⟩ := aff z hz
    simp only [AddMonoidHom.comp_apply,eq]
    change Λ.weierstrassP z = Λ.weierstrassP z - E.b₂/12 + E.b₂/12 ∧
      Λ.derivWeierstrassP z =
        2*(Λ.derivWeierstrassP z/2-(E.a₁*(Λ.weierstrassP z-E.b₂/12)+E.a₃)/2) +
        E.a₁*(Λ.weierstrassP z-E.b₂/12)+E.a₃
    constructor <;> ring
#print axioms gridModelUniform
end Q484.Height
