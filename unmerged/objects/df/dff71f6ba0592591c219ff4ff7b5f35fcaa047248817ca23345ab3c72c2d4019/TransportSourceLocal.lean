import Q484.CrystalFull.TransportPowerKillSquare
namespace Q484.Crystal
universe u
theorem transport_source_local {O R B C U X : Type u}
    [CommRing O] [CommRing R] [CommRing B] [CommRing C] [CommRing U] [CommRing X]
    [Algebra O R] [Algebra O B] [Algebra O U] [Algebra B U] [IsScalarTower O B U]
    [Algebra R C] [Algebra O C] [IsScalarTower O R C]
    [Algebra R X] [Algebra O X] [IsScalarTower O R X]
    [Algebra C X] [IsScalarTower R C X]
    (d : B) (e : C) [IsLocalization.Away d U] [IsLocalization.Away e X]
    (f : B →ₐ[O] C) (h : f d = e) :
    ∃ l : U →ₐ[O] X, ∀ z, algebraMap C X (f z) = l (algebraMap B U z) := by
  let a := ((IsScalarTower.toAlgHom R C X).restrictScalars O).comp f
  have hu : IsUnit (a d) := by
    change IsUnit (algebraMap C X (f d))
    rw [h]
    exact IsLocalization.Away.algebraMap_isUnit e
  exact ⟨IsLocalization.Away.liftAlgHom d (f:=a) hu, fun z =>
    (IsLocalization.Away.lift_eq d (S:=U) (g:=a.toRingHom) hu z).symm⟩

theorem transport_source_shared
    {R RA₀ : Type u} [CommRing R] [CommRing RA₀] [Algebra RA₀ R]
    (A₀ : WeierstrassCurve.Affine RA₀)
   {Y JA X Z : Type u} [CommRing Y] [CommRing JA]
  [CommRing X] [CommRing Z]
  [Algebra R Y] [Algebra R JA]
  [Algebra R X] [Algebra R Z]
  [Algebra (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) JA] [Algebra (pdInfinityRing (A₀.map (algebraMap RA₀ R))) JA] [Algebra Y JA] [Algebra (pdAffineIntersection (A₀.map (algebraMap RA₀ R))) JA] [Algebra (pdInfinityRing (A₀.map (algebraMap RA₀ R))) Y]
  [IsScalarTower R (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) JA] [IsScalarTower R (pdInfinityRing (A₀.map (algebraMap RA₀ R))) JA] [IsScalarTower R Y JA]
  [IsScalarTower R (pdAffineIntersection (A₀.map (algebraMap RA₀ R))) JA] [IsScalarTower R (pdInfinityRing (A₀.map (algebraMap RA₀ R))) Y]
  [IsScalarTower (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) (pdAffineIntersection (A₀.map (algebraMap RA₀ R))) JA] [IsScalarTower (pdInfinityRing (A₀.map (algebraMap RA₀ R))) (pdAffineIntersection (A₀.map (algebraMap RA₀ R))) JA] [IsScalarTower (pdInfinityRing (A₀.map (algebraMap RA₀ R))) Y JA]
  [Algebra Y Z] [Algebra (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) Z] [Algebra X Z] [Algebra JA Z] [Algebra (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) X]
  [IsScalarTower R Y Z] [IsScalarTower R (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) Z] [IsScalarTower R X Z]
  [IsScalarTower R JA Z] [IsScalarTower R (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) X]
  [IsScalarTower Y JA Z] [IsScalarTower (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) JA Z] [IsScalarTower (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) X Z]
  (aA bA : (pdInfinityRing (A₀.map (algebraMap RA₀ R)))) (cA dA : (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))))
  [IsLocalization.Away aA (pdAffineIntersection (A₀.map (algebraMap RA₀ R)))] [IsLocalization.Away bA Y]
  [IsLocalization.Away (aA*bA) JA] [IsLocalization.Away (algebraMap (pdInfinityRing (A₀.map (algebraMap RA₀ R))) Y aA) JA]
  [IsLocalization.Away cA JA] [IsLocalization.Away dA X]
  [IsLocalization.Away (cA*dA) Z] [IsLocalization.Away (algebraMap (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) X cA) Z]
   {VA₀ SA₀ UA₀ HA₀ : Type u} [CommRing VA₀] [CommRing SA₀]
  [CommRing UA₀] [CommRing HA₀]
  [Algebra RA₀ VA₀] [Algebra RA₀ SA₀]
  [Algebra RA₀ UA₀] [Algebra RA₀ HA₀]
  [Algebra A₀.CoordinateRing SA₀] [Algebra (pdInfinityRing A₀) SA₀] [Algebra VA₀ SA₀] [Algebra (pdAffineIntersection A₀) SA₀] [Algebra (pdInfinityRing A₀) VA₀]
  [IsScalarTower RA₀ A₀.CoordinateRing SA₀] [IsScalarTower RA₀ (pdInfinityRing A₀) SA₀] [IsScalarTower RA₀ VA₀ SA₀]
  [IsScalarTower RA₀ (pdAffineIntersection A₀) SA₀] [IsScalarTower RA₀ (pdInfinityRing A₀) VA₀]
  [IsScalarTower A₀.CoordinateRing (pdAffineIntersection A₀) SA₀] [IsScalarTower (pdInfinityRing A₀) (pdAffineIntersection A₀) SA₀] [IsScalarTower (pdInfinityRing A₀) VA₀ SA₀]
  [Algebra VA₀ HA₀] [Algebra A₀.CoordinateRing HA₀] [Algebra UA₀ HA₀] [Algebra SA₀ HA₀] [Algebra A₀.CoordinateRing UA₀]
  [IsScalarTower RA₀ VA₀ HA₀] [IsScalarTower RA₀ A₀.CoordinateRing HA₀] [IsScalarTower RA₀ UA₀ HA₀]
  [IsScalarTower RA₀ SA₀ HA₀] [IsScalarTower RA₀ A₀.CoordinateRing UA₀]
  [IsScalarTower VA₀ SA₀ HA₀] [IsScalarTower A₀.CoordinateRing SA₀ HA₀] [IsScalarTower A₀.CoordinateRing UA₀ HA₀]
  (aA₀ bA₀ : (pdInfinityRing A₀)) (cA₀ dA₀ : A₀.CoordinateRing)
  [IsLocalization.Away aA₀ (pdAffineIntersection A₀)] [IsLocalization.Away bA₀ VA₀]
  [IsLocalization.Away (aA₀*bA₀) SA₀] [IsLocalization.Away (algebraMap (pdInfinityRing A₀) VA₀ aA₀) SA₀]
  [IsLocalization.Away cA₀ SA₀] [IsLocalization.Away dA₀ UA₀]
  [IsLocalization.Away (cA₀*dA₀) HA₀] [IsLocalization.Away (algebraMap A₀.CoordinateRing UA₀ cA₀) HA₀]
  [Algebra RA₀ X] [Algebra RA₀ Y] [Algebra RA₀ Z]
  [IsScalarTower RA₀ R X] [IsScalarTower RA₀ R Y] [IsScalarTower RA₀ R Z]
    (hb : (traceCurveExtension A₀ R).infinity bA₀ = bA)
    (hc : (traceCurveExtension A₀ R).affine cA₀ = cA)
    (hd : (traceCurveExtension A₀ R).affine dA₀ = dA) :
    ∃ (pA₀ : UA₀ →ₐ[RA₀] X) (qA₀ : VA₀ →ₐ[RA₀] Y) (tA₀ : HA₀ →ₐ[RA₀] Z),
    (∀ x, tA₀ (algebraMap UA₀ HA₀ x) = algebraMap X Z (pA₀ x)) ∧
    (∀ y, tA₀ (algebraMap VA₀ HA₀ y) = algebraMap Y Z (qA₀ y)) ∧
    (∀ x, algebraMap (WeierstrassCurve.Affine.CoordinateRing (A₀.map (algebraMap RA₀ R))) X ((traceCurveExtension A₀ R).affine x) = pA₀ (algebraMap A₀.CoordinateRing UA₀ x)) ∧
    (∀ y, algebraMap (pdInfinityRing (A₀.map (algebraMap RA₀ R))) Y ((traceCurveExtension A₀ R).infinity y) = qA₀ (algebraMap (pdInfinityRing A₀) VA₀ y)) ∧
    (∀ z, algebraMap JA Z (algebraMap (pdAffineIntersection (A₀.map (algebraMap RA₀ R))) JA ((traceCurveExtension A₀ R).both z)) = tA₀ (algebraMap SA₀ HA₀ (algebraMap (pdAffineIntersection A₀) SA₀ z))) := by
  obtain ⟨p,hp⟩ := transport_source_local (O:=RA₀) (R:=R) (U:=UA₀) (X:=X) dA₀ dA (traceCurveExtension A₀ R).affine hd
  obtain ⟨q,hq⟩ := transport_source_local (O:=RA₀) (R:=R) (U:=VA₀) (X:=Y) bA₀ bA (traceCurveExtension A₀ R).infinity hb
  obtain ⟨t,ht⟩ := transport_source_local (O:=RA₀) (R:=R) (U:=HA₀) (X:=Z) (cA₀*dA₀) (cA*dA)
    (traceCurveExtension A₀ R).affine (by rw [map_mul,hc,hd])
  let A := A₀.map (algebraMap RA₀ R)
  have eq : (algebraMap JA Z).comp ((algebraMap (pdAffineIntersection A) JA).comp
      (traceCurveExtension A₀ R).both.toRingHom) =
      t.toRingHom.comp ((algebraMap SA₀ HA₀).comp (algebraMap (pdAffineIntersection A₀) SA₀)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (traceFrobY A₀))
    apply RingHom.ext
    intro x
    change algebraMap JA Z (algebraMap (pdAffineIntersection A) JA
      ((traceCurveExtension A₀ R).both (algebraMap A₀.CoordinateRing (pdAffineIntersection A₀) x))) =
      t (algebraMap SA₀ HA₀ (algebraMap (pdAffineIntersection A₀) SA₀
        (algebraMap A₀.CoordinateRing (pdAffineIntersection A₀) x)))
    unfold A
    rw [(traceCurveExtension A₀ R).left,← IsScalarTower.algebraMap_apply A₀.CoordinateRing (pdAffineIntersection A₀) SA₀,
      ← IsScalarTower.algebraMap_apply A₀.CoordinateRing SA₀ HA₀,
      ← IsScalarTower.algebraMap_apply (A₀.map (algebraMap RA₀ R)).CoordinateRing (pdAffineIntersection (A₀.map (algebraMap RA₀ R))) JA,
      ← IsScalarTower.algebraMap_apply (A₀.map (algebraMap RA₀ R)).CoordinateRing JA Z]
    exact ht x
  refine ⟨p,q,t,?_,?_,hp,hq,fun z => DFunLike.congr_fun eq z⟩
  · suffices h : t.toRingHom.comp (algebraMap UA₀ HA₀) =
        (algebraMap X Z).comp p.toRingHom from fun x => DFunLike.congr_fun h x
    apply IsLocalization.ringHom_ext (Submonoid.powers dA₀)
    apply RingHom.ext
    intro x
    change t (algebraMap UA₀ HA₀ (algebraMap A₀.CoordinateRing UA₀ x)) =
      algebraMap X Z (p (algebraMap A₀.CoordinateRing UA₀ x))
    rw [← hp,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,ht]
  · suffices h : t.toRingHom.comp (algebraMap VA₀ HA₀) =
        (algebraMap Y Z).comp q.toRingHom from fun x => DFunLike.congr_fun h x
    apply IsLocalization.ringHom_ext (Submonoid.powers bA₀)
    apply RingHom.ext
    intro x
    change t (algebraMap VA₀ HA₀ (algebraMap (pdInfinityRing A₀) VA₀ x)) =
      algebraMap Y Z (q (algebraMap (pdInfinityRing A₀) VA₀ x))
    have e := DFunLike.congr_fun eq (algebraMap (pdInfinityRing A₀) (pdAffineIntersection A₀) x)
    change algebraMap JA Z (algebraMap (pdAffineIntersection A) JA
      ((traceCurveExtension A₀ R).both (algebraMap (pdInfinityRing A₀) (pdAffineIntersection A₀) x))) =
      t (algebraMap SA₀ HA₀ (algebraMap (pdAffineIntersection A₀) SA₀
        (algebraMap (pdInfinityRing A₀) (pdAffineIntersection A₀) x))) at e
    unfold A at e
    have right : (traceCurveExtension A₀ R).both
        (algebraMap (pdInfinityRing A₀) (pdAffineIntersection A₀) x) =
        algebraMap (pdInfinityRing (A₀.map (algebraMap RA₀ R))) (pdAffineIntersection (A₀.map (algebraMap RA₀ R)))
          ((traceCurveExtension A₀ R).infinity x) := (traceCurveExtension A₀ R).right x
    rw [right,
      ← IsScalarTower.algebraMap_apply (pdInfinityRing A₀) (pdAffineIntersection A₀) SA₀,
      ← IsScalarTower.algebraMap_apply (pdInfinityRing (A₀.map (algebraMap RA₀ R))) (pdAffineIntersection (A₀.map (algebraMap RA₀ R))) JA] at e
    rw [← hq, IsScalarTower.algebraMap_apply VA₀ SA₀ HA₀,
      IsScalarTower.algebraMap_apply Y JA Z,← IsScalarTower.algebraMap_apply (pdInfinityRing A₀) VA₀ SA₀,
      ← IsScalarTower.algebraMap_apply (pdInfinityRing (A₀.map (algebraMap RA₀ R))) Y JA]
    exact e.symm
end Q484.Crystal
