import Q484.HeightFull.ActionPolarCover
import Q484.HeightFull.ActionPolarParam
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
theorem actionPolarScheme (π : T ⟶ C.variety) [IsMonHom π]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (e : C.variety.left ⟶ space (Fin 3) K)
    [IsClosedImmersion e] (b : K)
    {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic]
    (u : C.pointsOver ℂ ≃+ W.Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)

    (proj : ℂ →+ C.pointsOver ℂ)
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

    (nz : ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b →
       a ≠ 0 → markedPivotParam e a ≠ 0)
    (frames : ∀ (U : C.variety.left.Opens) (j c : Bool)
      (_ : ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U →
        polarDomain (C:=C) (actionPolarOpen e b) j a ∧ polarDomain (C:=C) (actionPolarOpen e b) c (a+r)),
      Nonempty (ActionPolarFrame (C:=C) L zero U (fun a _ =>
        (fiber a (polarGenerator e c (a+r) / polarGenerator e j a)).val))) :
    Nonempty (ActionMilneModel π e r) := by

  have hP := actionPolarOrigin e b u rep proj
  refine actionPolarCoord π e x r hr hn inc hzero ker L zero i complement ?_ fiber zeroEq act
    (actionPolarOpen e b) hP nz frames
  intro y
  obtain ⟨U,j,c,hy,h⟩ := actionPolarCover x r hr _ hP y
  obtain ⟨q⟩ := frames U j c h
  exact ⟨U,hy,q.chart,q.imm,q.overEq,q.origin⟩
#print axioms actionPolarScheme
end Q484.HeightFull
