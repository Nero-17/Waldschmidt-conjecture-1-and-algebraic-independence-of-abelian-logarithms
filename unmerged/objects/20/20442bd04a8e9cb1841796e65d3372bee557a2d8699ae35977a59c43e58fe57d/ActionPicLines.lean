import Q484.HeightFull.ActionPicBundle
import Q484.HeightFull.ActionPicFrames
import Q484.HeightFull.ActionPolarRingCubic
import Q484.HeightFull.ActionPolarSupply
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F]
    {C : AbelianVariety K} {T : Over (Spec (CommRingCat.of K))} [GrpObj T]
    [IsCommMonObj T]
    [Algebra K F] [Algebra K ℂ] [Algebra F ℂ] [IsScalarTower K F ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))
open Q484.Height.IntegralTorus
local notation "H" => schemePoints C.variety (Over.mk (fieldSpecMap K F))
local notation "V" => schemePoints T (Over.mk (fieldSpecMap K F))

open Q484.Height Q484.Height.MarkedUnit Filter Topology






open Q484.AddGraph Q484.Main Q484.Curve WeierstrassCurve.Projective

open Q484.Height.MarkedProjection

local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))

theorem actionPicLines [CharZero K]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (e : C.variety.left ⟶ space (Fin 3) K)
    [IsClosedImmersion e] (g₂ g₃ : K)
    [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).toAffine.IsElliptic]
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet (-g₂/4) (-g₃/4)))
    (u : C.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)

    (pic : ∀ x : C.points, x ≠ 0 →
      ∃ (T : Over (Spec (.of K))) (_ : GrpObj T) (_ : IsCommMonObj T)
        (π : T ⟶ C.variety) (_ : IsMonHom π), Nonempty (ActionPicBundle π e x)) :
    ∀ x : C.points, x ≠ 0 →
      ∃ (T : Over (Spec (.of K))) (_ : GrpObj T) (_ : IsCommMonObj T)
        (π : T ⟶ C.variety) (_ : IsMonHom π), Nonempty (ActionPolarLine π e (-g₃/4) x) := by
  intro x hx
  obtain ⟨T,grp,comm,π,mon,⟨D⟩⟩ := pic x hx
  letI := D.add
  letI := D.modu
  letI := D.hi
  letI := D.hinc
  have h := actionPolarRingCubic e (-g₂/4) (-g₃/4) he image
  obtain ⟨basis,⟨triv⟩⟩ := D.localBasis _ (actionPolarParam e (-g₃/4)) (actionPolarLe e (-g₃/4))
    (actionPolarOrigin e (-g₃/4) u rep 0)
    ((D.plane _ (actionPolarLe e (-g₃/4))).trans (actionPolarIdeal e (-g₃/4) (-g₂/4) h))
  refine ⟨T,grp,comm,π,mon,⟨{
    inc := D.inc, hinc := D.hinc, sq := D.sq,
    L := D.L, zero := D.zero, i := D.i, hi := D.hi, complement := D.complement,
    M := D.M, add := D.add, modu := D.modu, basis := basis, vec := D.vec,
    zeroEq := D.zeroEq, scalar := D.bilinear.scalar,
    trivial := actionPicFrames e g₂ g₃ u rep D.L D.zero x basis D.vec triv }⟩⟩

#print axioms actionPicLines
end Q484.HeightFull
