import Q484.CrystalFull.Descend72FamilySource32
import Q484.CrystalFull.Descend72GroupSquare23
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
set_option maxHeartbeats 3600000
theorem descend72FamilySquare33 {L k : Type} [Field L] [DecidableEq L] [IsAlgClosed L]
    [Field k] [DecidableEq k] [IsAlgClosed k] [Infinite k]
    (C : ValuationSubring L) (t : C →+* k) [IsLocalHom t]
    (τ : ResidueField C ≃+* k) (te : t = τ.toRingHom.comp (residue C))
    (Y : WeierstrassCurve k) [Y.IsElliptic] (α : AddMonoid.End Y.toAffine.Point)
    (U : WeierstrassCurve C) [U.IsElliptic]
    (sy : U.map t = Y)
    (ns : ∀ m : ℤ, α ≠ (m : AddMonoid.End Y.toAffine.Point))

    (N : WeierstrassCurve C) [N.IsElliptic]
    (sd : N.map t = Y)
    (n : ℤ)
    {X T : Scheme.{0}} (j : Spec (.of U.toAffine.CoordinateRing) ⟶ X)
    (l : Spec (.of N.toAffine.CoordinateRing) ⟶ T) [IsOpenImmersion j] [IsOpenImmersion l]
    (m : X ⟶ T) (b : T ⟶ Spec (.of ↥C))
    (hj : j ≫ m ≫ b = Spec.map (CommRingCat.ofHom (algebraMap C U.toAffine.CoordinateRing)))
    (hl : l ≫ b = Spec.map (CommRingCat.ofHom (algebraMap C N.toAffine.CoordinateRing)))
    (o : Spec (.of ↥C) ⟶ X) (o' : Spec (.of ↥C) ⟶ T)
    (ho : Disjoint (Set.range o) (Set.range j))
    (ho' : Disjoint (Set.range o') (Set.range l))
    [IsClosedImmersion o'] (cover : Set.range o' ∪ Set.range l = Set.univ)
    (sectionO : o' ≫ b = 𝟙 _) (zero : o ≫ m = o')
    (μ : pullback (m ≫ b) (m ≫ b) ⟶ X) (ν : pullback b b ⟶ T)
    (add : ∀ (Z : Scheme.{0}) (P Q : Z ⟶ X), P ≫ m ≫ b = Q ≫ m ≫ b →
      ∃ (W : Scheme.{0}) (e : W ⟶ Z), Epi e ∧
        e ≫ traceCurveAddition (m ≫ b) μ P Q ≫ m =
          e ≫ traceCurveAddition b ν (P ≫ m) (Q ≫ m))
    (source : ∀ P Q,
      (traceCanonicalChart C.toSubring.subtype U.toAffine j (U.map C.toSubring.subtype) rfl o ho).point (P+Q) =
        traceCurveAddition (m ≫ b) μ
          ((traceCanonicalChart C.toSubring.subtype U.toAffine j (U.map C.toSubring.subtype) rfl o ho).point P)
          ((traceCanonicalChart C.toSubring.subtype U.toAffine j (U.map C.toSubring.subtype) rfl o ho).point Q))
    (target : ∀ P Q,
      (traceCanonicalChart C.toSubring.subtype N.toAffine l (N.map C.toSubring.subtype) rfl o' ho').point (P+Q) =
        traceCurveAddition b ν
          ((traceCanonicalChart C.toSubring.subtype N.toAffine l (N.map C.toSubring.subtype) rfl o' ho').point P)
          ((traceCanonicalChart C.toSubring.subtype N.toAffine l (N.map C.toSubring.subtype) rfl o' ho').point Q))
    (spec : ∀ P, (traceCanonicalChart t U.toAffine j Y sy.symm o ho).point P ≫ m =
      (traceCanonicalChart t N.toAffine l Y sd.symm o' ho').point (α P + n • P)) :
    ∃ q : (U.map C.toSubring.subtype).toAffine.Point →+ (N.map C.toSubring.subtype).toAffine.Point, TraceRationalMap q ∧
      ∃ (u : (U.map C.toSubring.subtype).toAffine.Point →+ Y.toAffine.Point) (r : (N.map C.toSubring.subtype).toAffine.Point →+ Y.toAffine.Point),
      TracePointResidue (B := ↥C) C.toSubring.subtype t (U.map C.toSubring.subtype) Y u ∧
      TracePointResidue (B := ↥C) C.toSubring.subtype t (N.map C.toSubring.subtype) Y r ∧
      ∀ x, r (q x) = α (u x) + n • u x := by
  exact descend72FamilySource32 C t τ te Y α U sy ns N sd n j l m b hj hl o o' ho ho'
    cover sectionO zero μ ν (descend72GroupSquare23 m b μ ν add) source target spec

#print axioms descend72FamilySquare33
end Q484.CrystalFull
