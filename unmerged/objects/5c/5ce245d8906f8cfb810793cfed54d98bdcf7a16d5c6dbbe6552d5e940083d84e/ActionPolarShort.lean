import Q484.HeightFull.ActionPolarScheme
import Q484.HeightFull.MarkedCurvePoints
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
theorem actionPolarShort [CharZero K] (π : T ⟶ C.variety) [IsMonHom π]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (e : C.variety.left ⟶ space (Fin 3) K)
    [IsClosedImmersion e] (g₂ g₃ : K)
    [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).toAffine.IsElliptic]
    (u : C.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (x : schemePoints C.variety (Over.mk (𝟙 (Spec (.of K))))) (r : E)
    (hr : restrictPoints C.variety (fieldPointArrow K ℂ) x = r) (hn : r ≠ 0)
    (inc : schemeTorus K Unit ⟶ T)
    [hinc : IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T from inc)]
    (hzero : inc ≫ π = 1)
    (ker : ∀ (X : Over (Spec (.of K))) (y : X ⟶ T), y ≫ π = 1 →
      ∃! z : X ⟶ schemeTorus K Unit, z ≫ inc = y)
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    (i : Over.mk π.left ⟶ L) [hi : IsOpenImmersion i.left]
    (complement : Set.range i.left = (Set.range zero)ᶜ)
    (fiber : ∀ a : E, ℂ ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    (zeroEq : ∀ a, (fiber a 0).val = a.toMul.left ≫ zero)
    (act : ∀ y : G, ∀ a (v : ℂ), y.toMul.left ≫ i.left = (fiber a v).val →
      ∀ l : ℂˣ, (y + Additive.ofMul (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc)).toMul.left ≫ i.left =
        (fiber a ((l : ℂ) * v)).val)

    (frames : ∀ (U : C.variety.left.Opens) (j c : Bool)
      (_ : ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U →
        polarDomain (C:=C) (actionPolarOpen e (-g₃/4)) j a ∧ polarDomain (C:=C) (actionPolarOpen e (-g₃/4)) c (a+r)),
      Nonempty (ActionPolarFrame (C:=C) L zero U (fun a _ =>
        (fiber a (polarGenerator e c (a+r) / polarGenerator e j a)).val))) :
    Nonempty (ActionMilneModel π e r) := by


  refine actionPolarScheme π e (-g₃/4) u rep 0 x r hr hn inc hzero ker L zero i complement fiber zeroEq act ?_ frames
  intro a ha hne
  rw [← actionPolarEval e (-g₃/4) u rep a ha]
  apply actionPolarNonzero e (-g₃/4) u rep _ _ a ha hne
  · change algebraMap K ℂ (algebraMap K K 0) = 0
    simp
  · change algebraMap K ℂ (algebraMap K K (-g₃/4)) = _
    simp
#print axioms actionPolarShort
end Q484.HeightFull
