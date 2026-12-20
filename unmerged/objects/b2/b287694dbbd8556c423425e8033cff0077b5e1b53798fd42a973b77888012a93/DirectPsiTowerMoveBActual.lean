import Q484.SignedFull.DirectPsiTowerMoveB
import Q484.SingleCrystal.ChainNodeArchGridsEmbed
import Q484.SingleCrystal.ChainVectorSection
namespace Q484.JointCrystal.ManyNodeVectorModel
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (M : ManyNodeVectorModel K) {g₂ : K} (D : MarkedArchClassical M.E M.e M.s M.c g₂)

variable {F : Type} [Field F] [NumberField F] [Algebra K F]
    (g₃ : K) (φ : M.A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (deg : M.E.degree = 1) (τ : F →ₐ[K] ℂ)

open Q484.Height.SigmaPeriods
set_option synthInstance.maxSize 8192
open Q484.HeightDisk Q484.Crystal PowerSeries
variable {L : Type} [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    (σ : F →+* L) (E : WeierstrassCurve L) [E.IsElliptic]
    (P : M.A.pointsOver F →+ E.toAffine.Point)
    (hg : σ (algebraMap K F g₂) = E.c₄/12)
    (hx : ∀ a, a ≠ 0 → σ (markedX (φ a)) = affineCoords E.toAffine (P a) false + E.b₂/12)
    (hy : ∀ a, a ≠ 0 → σ (markedY (φ a)) = 2*affineCoords E.toAffine (P a) true +
      E.a₁*affineCoords E.toAffine (P a) false + E.a₃)
include D inj compat deg τ hg hx hy in
theorem towerMoveBAdd :
    ∀ a c : M.E.ambientPoints F, P (M.E.project _ a) ≠ 0 → P (M.E.project _ c) ≠ 0 →
      P (M.E.project _ a) + P (M.E.project _ c) ≠ 0 →
      σ (M.value (a+c)) = σ (M.value a) + σ (M.value c) -
        (longAffineSlope E (P (M.E.project _ a)) (P (M.E.project _ c)) + E.a₁/2) := by
  intro a c ha hc hs
  let A := M.archEmbed D g₃ φ inj compat deg τ
  choose lg law using fun b : M.A.pointsOver F =>
    D.onto (restrictPoints M.A.variety (changeArrow τ) b)
  have xy := markedArchAffineXY (A:=M.A) M.e g₂ g₃ φ inj compat τ D.projC D.X D.Y D.chart
  let d : MarkedArchSigmaData τ.toRingHom (algebraMap K F g₂)
      (fun b => markedX (φ b)) (fun b => markedY (φ b)) D.S lg := {
    C := M.A.pointsOver ℂ
    A := D.U₀
    X := D.X
    Y := D.Y
    ζ := D.ζ
    disc := D.disc
    emb := restrictPoints M.A.variety (changeArrow τ)
    proj := D.projC
    Λ := D.Λ
    quasi := D.quasi
    periods := D.h
    exactness := D.exactness
    law := law
    nz := fun a z he hn hz => ((map_ne_zero_iff _ A.inj).mpr hn)
      (he.symm.trans ((D.hz z).mp hz))
    hp := fun a z he hn => (xy a z he hn).1
    hy := fun a z he hn => (xy a z he hn).2
    ode := by
      intro v hv
      rw [show τ.toRingHom (algebraMap K F g₂) = algebraMap K ℂ g₂ from τ.commutes g₂]
      exact D.ode v hv }
  have hi : Function.Injective (vectorPairMap M.E (algebraMap K ℂ) (fun _ => M.c)) := by
    intro x y he
    have ne : M.E.project _ a ≠ 0 := fun h => ha (by rw [h,map_zero])
    have nn : D.projC (lg (M.E.project _ a)) ≠ 0 := by
      rw [law]; exact (map_ne_zero_iff _ A.inj).mpr ne
    have h := (D.ch _ x nn).trans ((congrArg (_ + ·) he).trans (D.ch _ y nn).symm)
    have hz := (map_sub D.expV _ _).trans (sub_eq_zero.mpr h)
    simp only [Prod.mk_sub_mk,sub_self,add_sub_add_right_eq_sub] at hz
    exact sub_eq_zero.mp (D.vertical _ hz)
  exact rankArchVectorAdd d (M.E.project _) M.value D.expV _ hi
    (vectorLocalAtZero M.E M.e M.s) (restrictPoints M.E.total (changeArrow τ)) D.ch
    (fun x hn => (A.readV x hn).symm) σ E P hg hx hy a c ha hc hs
#print axioms towerMoveBAdd
end
end Q484.JointCrystal.ManyNodeVectorModel

