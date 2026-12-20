import Q484.CrystalFull.TransportTorsorQuotient24
import Q484.CrystalFull.TransportPowerKillRings
import Q484.CrystalFull.TransportLiftSquareFactor
import Q484.CrystalFull.TransportPowerKillTwin
import Q484.CrystalFull.TransportLiftSquareHenselCharts
namespace Q484.Crystal
universe u
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency true
variable {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
theorem transport_reference_reduce_local24 {I : Ideal R} (g : DividedPowers I) (m : R)
    (hm : I = Ideal.span {m}) {p n : ℕ} (hp : p.Prime) (hn : (p:R)^n = 0)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] (T : WeierstrassCurve.Affine R) [T.IsElliptic]
    {k : Type u} [CommRing k] [Algebra k K] (E F : WeierstrassCurve.Affine k)
    (eq : E.map (algebraMap k K) = (W.map (algebraMap R K)))
    (eqT : F.map (algebraMap k K) = T.map (algebraMap R K))
    (sur : Function.Surjective (algebraMap R K))
    (nil : ∀ z, algebraMap R K z = 0 → IsNilpotent z)
    (ker : RingHom.ker (algebraMap R K) ≤ I)
   {V JW U S : Type u} [CommRing V] [CommRing JW]
  [CommRing U] [CommRing S]
  [Algebra R V] [Algebra R JW]
  [Algebra R U] [Algebra R S]
  [Algebra W.CoordinateRing JW] [Algebra (pdInfinityRing W) JW] [Algebra V JW] [Algebra (pdAffineIntersection W) JW] [Algebra (pdInfinityRing W) V]
  [IsScalarTower R W.CoordinateRing JW] [IsScalarTower R (pdInfinityRing W) JW] [IsScalarTower R V JW]
  [IsScalarTower R (pdAffineIntersection W) JW] [IsScalarTower R (pdInfinityRing W) V]
  [IsScalarTower W.CoordinateRing (pdAffineIntersection W) JW] [IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) JW] [IsScalarTower (pdInfinityRing W) V JW]
  [Algebra V S] [Algebra W.CoordinateRing S] [Algebra U S] [Algebra JW S] [Algebra W.CoordinateRing U]
  [IsScalarTower R V S] [IsScalarTower R W.CoordinateRing S] [IsScalarTower R U S]
  [IsScalarTower R JW S] [IsScalarTower R W.CoordinateRing U]
  [IsScalarTower V JW S] [IsScalarTower W.CoordinateRing JW S] [IsScalarTower W.CoordinateRing U S]
   {V₁ JW₁ U₁ S₁ : Type u} [CommRing V₁] [CommRing JW₁]
  [CommRing U₁] [CommRing S₁]
  [Algebra k V₁] [Algebra k JW₁]
  [Algebra k U₁] [Algebra k S₁]
  [Algebra E.CoordinateRing JW₁] [Algebra (pdInfinityRing E) JW₁] [Algebra V₁ JW₁] [Algebra (pdAffineIntersection E) JW₁] [Algebra (pdInfinityRing E) V₁]
  [IsScalarTower k E.CoordinateRing JW₁] [IsScalarTower k (pdInfinityRing E) JW₁] [IsScalarTower k V₁ JW₁]
  [IsScalarTower k (pdAffineIntersection E) JW₁] [IsScalarTower k (pdInfinityRing E) V₁]
  [IsScalarTower E.CoordinateRing (pdAffineIntersection E) JW₁] [IsScalarTower (pdInfinityRing E) (pdAffineIntersection E) JW₁] [IsScalarTower (pdInfinityRing E) V₁ JW₁]
  [Algebra V₁ S₁] [Algebra E.CoordinateRing S₁] [Algebra U₁ S₁] [Algebra JW₁ S₁] [Algebra E.CoordinateRing U₁]
  [IsScalarTower k V₁ S₁] [IsScalarTower k E.CoordinateRing S₁] [IsScalarTower k U₁ S₁]
  [IsScalarTower k JW₁ S₁] [IsScalarTower k E.CoordinateRing U₁]
  [IsScalarTower V₁ JW₁ S₁] [IsScalarTower E.CoordinateRing JW₁ S₁] [IsScalarTower E.CoordinateRing U₁ S₁]

    (d : W.CoordinateRing) (b : pdInfinityRing W) (h : W.CoordinateRing)
    (d₁ : E.CoordinateRing) (b₁ : pdInfinityRing E) (h₁ : E.CoordinateRing)
    (hd : (traceCurveExtension E K).affine d₁ ≍ (traceCurveExtension W K).affine d)
    (hb : (traceCurveExtension E K).infinity b₁ ≍ (traceCurveExtension W K).infinity b)
    (hh : (traceCurveExtension E K).affine h₁ ≍ (traceCurveExtension W K).affine h)
    [IsLocalization.Away d U] [IsLocalization.Away b V] [IsLocalization.Away h S]
    [IsLocalization.Away d₁ U₁] [IsLocalization.Away b₁ V₁] [IsLocalization.Away h₁ S₁]
    (e : W.CoordinateRing) (he : h = (traceFrobY W * e)*d)
    (hl : let f := traceCurveExtension W K
          let D := W.map (algebraMap R K)
          IsLocalization.Away (traceFrobY D * f.affine e) (Localization.Away (traceTransportOverlapMap D (f.infinity b))))
    (wl : F.CoordinateRing →ₐ[k] U₁) (wr : pdInfinityRing F →ₐ[k] V₁)
    (wh : pdAffineIntersection F →ₐ[k] S₁)
    (wu : ∀ x, wh (algebraMap F.CoordinateRing (pdAffineIntersection F) x) = algebraMap U₁ S₁ (wl x))
    (wv : ∀ x, wh (traceTransportOverlapMap F x) = algebraMap V₁ S₁ (wr x)) :
    ∃ (w : PrimitiveCover R T.CoordinateRing (pdInfinityRing T) (pdAffineIntersection T)
        U V S PUnit.{u+1} PUnit.{u+1} (ULift.{u} Bool))
      (gu : U₁ →+* U ⧸ (I.map (algebraMap R U))) (gv : V₁ →+* V ⧸ (I.map (algebraMap R V))),
      w.realized g (p^n) ∧
      (∀ z r, algebraMap k K z = algebraMap R K r →
        gu (algebraMap E.CoordinateRing U₁ (algebraMap k E.CoordinateRing z)) = Ideal.Quotient.mk _ (algebraMap R U r)) ∧
      (∀ i, gu (algebraMap E.CoordinateRing U₁ (![traceFrobX E,traceFrobY E] i)) =
        Ideal.Quotient.mk _ (algebraMap W.CoordinateRing U (![traceFrobX W,traceFrobY W] i))) ∧
      (∀ i, gu (wl (![traceFrobX F,traceFrobY F] i)) =
        Ideal.Quotient.mk _ (w.left.f PUnit.unit (![traceFrobX T,traceFrobY T] i))) ∧
      (∀ z r, algebraMap k K z = algebraMap R K r →
        gv (algebraMap (pdInfinityRing E) V₁ (algebraMap k (pdInfinityRing E) z)) = Ideal.Quotient.mk _ (algebraMap R V r)) ∧
      (∀ i, gv (algebraMap (pdInfinityRing E) V₁ (![traceFrobT E,traceFrobZ E] i)) =
        Ideal.Quotient.mk _ (algebraMap (pdInfinityRing W) V (![traceFrobT W,traceFrobZ W] i))) ∧
      (∀ i, gv (wr (![traceFrobT F,traceFrobZ F] i)) =
        Ideal.Quotient.mk _ (w.right.f PUnit.unit (![traceFrobT T,traceFrobZ T] i)))

    := by
  let f := traceCurveExtension W K
  let D := W.map (algebraMap R K)
  obtain ⟨V₀,JW₀,U₀,S₀,inst0,inst1,inst2,inst3,inst4,inst5,inst6,inst7,inst8,inst9,inst10,inst11,inst12,inst13,inst14,inst15,inst16,inst17,inst18,inst19,inst20,inst21,inst22,inst23,inst24,inst25,inst26,inst27,inst28,inst29,inst30,inst31,inst32,inst33,inst34,inst35,inst36,inst37,inst38,inst39,inst40,_⟩ :=
    transport_reference_rings D (f.infinity b) (f.affine e) (f.affine d) hl
  have hh₀ : f.affine h = ((traceFrobY D * f.affine e)*f.affine d) := by
    rw [he,map_mul,map_mul,f.y]
  letI : IsLocalization.Away (f.affine h) S₀ := by rw [hh₀]; infer_instance
  letI : Algebra R U₀ := ((algebraMap K U₀).comp (algebraMap R K)).toAlgebra
  letI : IsScalarTower R K U₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower R D.CoordinateRing U₀ := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply R K U₀,IsScalarTower.algebraMap_apply R K D.CoordinateRing,
      ← IsScalarTower.algebraMap_apply K D.CoordinateRing U₀]
  letI : Algebra R V₀ := ((algebraMap K V₀).comp (algebraMap R K)).toAlgebra
  letI : IsScalarTower R K V₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower R (pdInfinityRing D) V₀ := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply R K V₀,IsScalarTower.algebraMap_apply R K (pdInfinityRing D),
      ← IsScalarTower.algebraMap_apply K (pdInfinityRing D) V₀]
  letI : Algebra R S₀ := ((algebraMap K S₀).comp (algebraMap R K)).toAlgebra
  letI : IsScalarTower R K S₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower R D.CoordinateRing S₀ := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply R K S₀,IsScalarTower.algebraMap_apply R K D.CoordinateRing,
      ← IsScalarTower.algebraMap_apply K D.CoordinateRing S₀]
  letI : Algebra k U₀ := ((algebraMap K U₀).comp (algebraMap k K)).toAlgebra
  letI : IsScalarTower k K U₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k D.CoordinateRing U₀ := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply k K U₀,IsScalarTower.algebraMap_apply k K D.CoordinateRing,
      ← IsScalarTower.algebraMap_apply K D.CoordinateRing U₀]
  letI : Algebra k V₀ := ((algebraMap K V₀).comp (algebraMap k K)).toAlgebra
  letI : IsScalarTower k K V₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k (pdInfinityRing D) V₀ := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply k K V₀,IsScalarTower.algebraMap_apply k K (pdInfinityRing D),
      ← IsScalarTower.algebraMap_apply K (pdInfinityRing D) V₀]
  letI : Algebra k S₀ := ((algebraMap K S₀).comp (algebraMap k K)).toAlgebra
  letI : IsScalarTower k K S₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k D.CoordinateRing S₀ := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply k K S₀,IsScalarTower.algebraMap_apply k K D.CoordinateRing,
      ← IsScalarTower.algebraMap_apply K D.CoordinateRing S₀]

  exact transport_reference_quotient24 (JW:=JW) (JW₀:=JW₀) (JW₁:=JW₁)
      (U:=U) (V:=V) (S:=S) (U₀:=U₀) (V₀:=V₀) (S₀:=S₀)
      g m hm hp hn W T E F eq eqT sur nil ker d b h d₁ b₁ h₁ hd hb hh wl wr wh wu wv
#print axioms transport_reference_reduce_local24
end Q484.Crystal
