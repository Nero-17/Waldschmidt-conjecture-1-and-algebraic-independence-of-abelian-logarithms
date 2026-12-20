import Q484.HeightFull.ActionPolarFinite
import Q484.HeightFull.ActionPolarTriple
import Q484.HeightFull.ActionPolarShort
import Q484.HeightFull.ActionPolarExact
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

structure ActionPolarSource (π : T ⟶ C.variety) [IsMonHom π]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K) (x : BK) where
  inc : schemeTorus K Unit ⟶ T
  [hinc : IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T from inc)]
  scale : ∀ X : Over (Spec (.of K)), (X ⟶ schemeTorus K Unit) → (X ⟶ T) → (X ⟶ T)
  nat : ∀ X Y (f : X ⟶ Y) z y, f ≫ scale Y z y = scale X (f ≫ z) (f ≫ y)
  atOne : scale (schemeTorus K Unit) (𝟙 _) 1 = inc
  overEq : ∀ X z y, scale X z y ≫ π = y ≫ π
  free : ∀ X (y w : X ⟶ T), y ≫ π = w ≫ π → ∃! z, scale X z y = w
  compat : ∀ X z (y w : X ⟶ T), scale X z (y*w) = y * scale X z w
  L : Over C.variety.left
  zero : C.variety.left ⟶ L.left
  i : Over.mk π.left ⟶ L
  [hi : IsOpenImmersion i.left]
  complement : Set.range i.left = (Set.range zero)ᶜ
  fiber : ∀ a : E, ℂ ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left}
  zeroEq : ∀ a, (fiber a 0).val = a.toMul.left ≫ zero
  scalar : ∀ y : G, ∀ a (v : ℂ), y.toMul.left ≫ i.left = (fiber a v).val →
      ∀ l : ℂˣ, (scale _ (unitPoint K ℂ Unit (fun _ => Additive.ofMul l)) y.toMul).left ≫ i.left =
        (fiber a ((l : ℂ) * v)).val
  unitFrame : ActionPolarFrame (C:=C) L zero (actionPolarU C x) (fun a _ => (fiber a 1).val)
  dualFrame : ActionPolarFrame (C:=C) L zero (actionPolarV C x (actionPolarOpen e b))
    (fun a _ => (fiber a (1 / polarGenerator e true a)).val)
  shiftedFrame : ActionPolarFrame (C:=C) L zero (actionPolarW C x (actionPolarOpen e b))
    (fun a _ => (fiber a (polarGenerator e true (a + restrictPoints C.variety (fieldPointArrow K ℂ) x))).val)

theorem actionPolarSource [CharZero K] (π : T ⟶ C.variety) [IsMonHom π]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (e : C.variety.left ⟶ space (Fin 3) K)
    [IsClosedImmersion e] (g₂ g₃ : K)
    [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).toAffine.IsElliptic]
    (u : C.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)

    (x : BK) (hn : restrictPoints C.variety (fieldPointArrow K ℂ) x ≠ 0)
    (D : ActionPolarSource π e (-g₃/4) x) :
    ∃ m : ActionMilneModel π e (restrictPoints C.variety (fieldPointArrow K ℂ) x),
      m.inc = D.inc ∧ m.Uₐ = actionPolarU C x ∧ m.L = D.L ∧ HEq m.i D.i ∧ HEq m.eU D.unitFrame.chart := by
  letI := D.hinc
  letI := D.hi
  obtain ⟨hz,ker,act⟩ := actionPolarExact π D.inc D.scale D.nat D.atOne D.overEq D.free D.compat D.L D.i D.fiber D.scalar
  have hP := actionPolarOrigin e (-g₃/4) u rep 0
  obtain ⟨hu,ha,hb,_,_,_,cover⟩ := actionPolarTriple C x _ rfl hn _ hP
  refine actionPolarFinite π e _ hn D.inc hz ker D.L D.zero D.i D.complement D.fiber D.zeroEq act
    _ hP ?_ _ _ _ hu ha hb cover D.unitFrame D.dualFrame D.shiftedFrame
  intro a ha hne
  rw [← actionPolarEval e (-g₃/4) u rep a ha]
  apply actionPolarNonzero e (-g₃/4) u rep _ _ a ha hne
  · change algebraMap K ℂ (algebraMap K K 0) = 0
    simp
  · change algebraMap K ℂ (algebraMap K K (-g₃/4)) = _
    simp
#print axioms actionPolarSource
end Q484.HeightFull
