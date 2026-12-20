import Q484.SingleCrystal.ChainWindowFW
import Q484.HeightFull.MarkedArchUni
import Q484.HeightComplex.MarkedChartPackage
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Filter Topology
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
    {L : Type} [Field L]

structure WindowChart (D : EllipticChart J) (P : FW.Periods) (Λ quasi : ℤ × ℤ →+ ℂ) (i : I)
    (W : WeierstrassCurve.Affine L) (F : Type) [Field F] [Algebra L F] [Algebra F ℂ] where
  fwData : WindowFW D P Λ quasi i
  aux : ℂ → ℂ
  disc : SlopeDisc D.S aux D.X D.Y D.ζ ⊤
  u : ℂ →+ ((W.baseChange F).baseChange ℂ).Point
  aff : ∀ t, D.S t ≠ 0 → ∃ he, u t = .some (D.X t) (D.Y t/2) he
  zeroes : ∀ z, D.S z = 0 ↔ u z = 0
  hs : ∀ j, D.s i j = -2 * D.X (D.q i j) / D.Y (D.q i j)
  exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z
  onto : Function.Surjective u

namespace MarkedArchClassical
variable [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} [Algebra L ℂ] {c g₂ g₃ : L}
    (data : MarkedArchClassical E e s c g₂)

noncomputable def windowChart (D : EllipticChart J) (hS : D.S = data.S)
    (hx : D.X = data.X) (hX : data.X = FW.wp data.periods)
    (hY : D.Y = data.Y) (hz : D.ζ = data.ζ)
    (dlmf : DlmfZetaPrime) (compact : FW.RainerCompact data.periods) (i : I)
    (hs : ∀ j, D.s i j = -2 * D.X (D.q i j) / D.Y (D.q i j))
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (affine : ∀ z, data.S z ≠ 0 → ∃ h, proj z = .some (data.X z) (data.Y z/2) h)
    (zeros : ∀ z, data.S z = 0 ↔ proj z = 0)
    (surj : Function.Surjective proj)
    (F : Type) [Field F] [CharZero F] [Algebra L F] [Algebra F ℂ] [IsScalarTower L F ℂ] :
    WindowChart D data.periods data.Λ data.quasi i (markedShort g₂ g₃) F :=
  let exactness := fun z => (zeros z).symm.trans ((data.hz z).trans (data.exactness z))
  let spec := markedArchUni g₂ g₃ proj affine zeros exactness surj F
  { fwData := data.chartWindowFW D hS hx hX hY hz dlmf compact i
    aux := data.U₀
    disc := by rw [hS,hx,hY,hz]; exact data.disc
    u := (markedTransport (markedComplexCurve (F:=F) g₂ g₃)).symm.toAddMonoidHom.comp proj
    aff := by rw [hS,hx,hY]; exact spec.1
    zeroes := by rw [hS]; exact spec.2.1
    hs := hs
    exactness := spec.2.2.1
    onto := spec.2.2.2.1 }

#print axioms windowChart
end MarkedArchClassical
end Q484.HeightFull

