import Q484.CrystalFull.TransportTorsorAutoLevel24
import Q484.CrystalFull.TransportTorsorRealized24
import Q484.CrystalFull.TransportPowerKillLevel
import Q484.CrystalFull.TransportPowerKillRings
import Q484.CrystalFull.TransportLiftSquareFactor
import Q484.CrystalFull.TransportPowerKillTwin
import Q484.CrystalFull.TransportLiftSquareHenselCharts
namespace Q484.Crystal
universe u
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency true
variable {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
theorem transport_reference_chart24 {I : Ideal R} (g : DividedPowers I) (m : R)
    (hm : I = Ideal.span {m}) {p n : ℕ} (hp : p.Prime) (hn : (p:R)^n = 0)

    {O k : Type u} [CommRing O] [CommRing k] [Algebra O R] [Algebra O k] [Algebra k K]
    (A : WeierstrassCurve.Affine O) [A.IsElliptic] (A₂ : WeierstrassCurve.Affine O) [A₂.IsElliptic]
    (comm : ∀ z, algebraMap k K (algebraMap O k z) = algebraMap R K (algebraMap O R z))
    (sur : Function.Surjective (algebraMap R K))
    (nil : ∀ z, algebraMap R K z = 0 → IsNilpotent z)
    (ker : RingHom.ker (algebraMap R K) ≤ I)
    (b : pdInfinityRing A) (e d : A.CoordinateRing) (n₀ : ℕ)
    (ov : ReferenceOpen (A.map (algebraMap O k)) ((traceCurveExtension A k).infinity b)
      ((traceCurveExtension A k).affine e) ((traceCurveExtension A k).affine d) n₀)
   {V₁ JW₁ U₁ S₁ : Type u} [CommRing V₁] [CommRing JW₁]
  [CommRing U₁] [CommRing S₁]
  [Algebra k V₁] [Algebra k JW₁]
  [Algebra k U₁] [Algebra k S₁]
  [Algebra (A.map (algebraMap O k)).CoordinateRing JW₁] [Algebra (pdInfinityRing (A.map (algebraMap O k))) JW₁] [Algebra V₁ JW₁] [Algebra (pdAffineIntersection (A.map (algebraMap O k))) JW₁] [Algebra (pdInfinityRing (A.map (algebraMap O k))) V₁]
  [IsScalarTower k (A.map (algebraMap O k)).CoordinateRing JW₁] [IsScalarTower k (pdInfinityRing (A.map (algebraMap O k))) JW₁] [IsScalarTower k V₁ JW₁]
  [IsScalarTower k (pdAffineIntersection (A.map (algebraMap O k))) JW₁] [IsScalarTower k (pdInfinityRing (A.map (algebraMap O k))) V₁]
  [IsScalarTower (A.map (algebraMap O k)).CoordinateRing (pdAffineIntersection (A.map (algebraMap O k))) JW₁] [IsScalarTower (pdInfinityRing (A.map (algebraMap O k))) (pdAffineIntersection (A.map (algebraMap O k))) JW₁] [IsScalarTower (pdInfinityRing (A.map (algebraMap O k))) V₁ JW₁]
  [Algebra V₁ S₁] [Algebra (A.map (algebraMap O k)).CoordinateRing S₁] [Algebra U₁ S₁] [Algebra JW₁ S₁] [Algebra (A.map (algebraMap O k)).CoordinateRing U₁]
  [IsScalarTower k V₁ S₁] [IsScalarTower k (A.map (algebraMap O k)).CoordinateRing S₁] [IsScalarTower k U₁ S₁]
  [IsScalarTower k JW₁ S₁] [IsScalarTower k (A.map (algebraMap O k)).CoordinateRing U₁]
  [IsScalarTower V₁ JW₁ S₁] [IsScalarTower (A.map (algebraMap O k)).CoordinateRing JW₁ S₁] [IsScalarTower (A.map (algebraMap O k)).CoordinateRing U₁ S₁]


    [IsLocalization.Away ((traceCurveExtension A k).affine d) U₁]
    [IsLocalization.Away ((traceCurveExtension A k).infinity b) V₁]
    [IsLocalization.Away ((traceFrobY (A.map (algebraMap O k)) * (traceCurveExtension A k).affine e)*
      (traceCurveExtension A k).affine d) S₁]
    (wl : (A₂.map (algebraMap O k)).CoordinateRing →ₐ[k] U₁) (wr : pdInfinityRing (A₂.map (algebraMap O k)) →ₐ[k] V₁)
    (wh : pdAffineIntersection (A₂.map (algebraMap O k)) →ₐ[k] S₁)
    (wu : ∀ x, wh (algebraMap (A₂.map (algebraMap O k)).CoordinateRing (pdAffineIntersection (A₂.map (algebraMap O k))) x) = algebraMap U₁ S₁ (wl x))
    (wv : ∀ x, wh (traceTransportOverlapMap (A₂.map (algebraMap O k)) x) = algebraMap V₁ S₁ (wr x)) :

    let W := A.map (algebraMap O R)
    let B := (traceCurveExtension A R).infinity b
    let C := (traceCurveExtension A R).affine e
    let D := (traceCurveExtension A R).affine d
    IsCoprime (traceFrobZ W) B ∧ IsCoprime (traceFrobY W * C) D ∧
    ∃ (V JW U S : Type u) (_ : CommRing V) (_ : CommRing JW) (_ : CommRing U) (_ : CommRing S)
   (_ : Algebra R V) (_ : Algebra R JW) (_ : Algebra R U) (_ : Algebra R S)
   (_ : Algebra W.CoordinateRing JW) (_ : Algebra (pdInfinityRing W) JW) (_ : Algebra V JW)
   (_ : Algebra (pdAffineIntersection W) JW) (_ : Algebra (pdInfinityRing W) V)
   (_ : IsScalarTower R V JW) (_ : IsScalarTower R W.CoordinateRing JW) (_ : IsScalarTower R (pdInfinityRing W) JW) (_ : IsScalarTower R (pdAffineIntersection W) JW) (_ : IsScalarTower R (pdInfinityRing W) V)
   (_ : IsScalarTower W.CoordinateRing (pdAffineIntersection W) JW)
   (_ : IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) JW) (_ : IsScalarTower (pdInfinityRing W) V JW)
   (_ : Algebra V S) (_ : Algebra W.CoordinateRing S) (_ : Algebra U S) (_ : Algebra JW S) (_ : Algebra W.CoordinateRing U)
   (_ : IsScalarTower R V S) (_ : IsScalarTower R W.CoordinateRing S) (_ : IsScalarTower R U S)
   (_ : IsScalarTower R JW S) (_ : IsScalarTower R W.CoordinateRing U)
   (_ : IsScalarTower V JW S) (_ : IsScalarTower W.CoordinateRing JW S) (_ : IsScalarTower W.CoordinateRing U S)
   (_ : IsLocalization.Away (traceFrobZ W * B) JW) (_ : IsLocalization.Away (algebraMap (pdInfinityRing W) V (traceFrobZ W)) JW) (_ : IsLocalization.Away (traceFrobY W * C) JW) (_ : IsLocalization.Away (algebraMap W.CoordinateRing U (traceFrobY W * C)) S) (_ : IsLocalization.Away B V) (_ : IsLocalization.Away D U) (_ : IsLocalization.Away ((traceFrobY W * C)*D) S),
    ∃ (w : PrimitiveCover R (A₂.map (algebraMap O R)).CoordinateRing (pdInfinityRing (A₂.map (algebraMap O R))) (pdAffineIntersection (A₂.map (algebraMap O R)))
        U V S PUnit.{u+1} PUnit.{u+1} (ULift.{u} Bool))
      (gu : U₁ →+* U ⧸ (I.map (algebraMap R U))) (gv : V₁ →+* V ⧸ (I.map (algebraMap R V))),
      w.realized g (p^n) ∧
      (let T := A₂.map (algebraMap O R)
       let L := (Ideal.Quotient.mkₐ R (I.map (algebraMap R U))).comp (w.left.f PUnit.unit)
       let H := (Ideal.Quotient.mkₐ R (I.map (algebraMap R V))).comp (w.right.f PUnit.unit)
       let x := fun z => Q484.CrystalFull.torsorResidue22 R I U S (L z)
       let t := fun z => Q484.CrystalFull.torsorResidue22 R I V S (H z)
       t (traceFrobT T) = x (traceFrobX T) * t (traceFrobZ T) ∧
         x (traceFrobY T) * t (traceFrobZ T) = 1) ∧
      (∀ z r, algebraMap k K z = algebraMap R K r →
        gu (algebraMap (A.map (algebraMap O k)).CoordinateRing U₁ (algebraMap k (A.map (algebraMap O k)).CoordinateRing z)) = Ideal.Quotient.mk _ (algebraMap R U r)) ∧
      (∀ i, gu (algebraMap (A.map (algebraMap O k)).CoordinateRing U₁ (![traceFrobX (A.map (algebraMap O k)),traceFrobY (A.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (algebraMap W.CoordinateRing U (![traceFrobX W,traceFrobY W] i))) ∧
      (∀ i, gu (wl (![traceFrobX (A₂.map (algebraMap O k)),traceFrobY (A₂.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (w.left.f PUnit.unit (![traceFrobX (A₂.map (algebraMap O R)),traceFrobY (A₂.map (algebraMap O R))] i))) ∧
      (∀ z r, algebraMap k K z = algebraMap R K r →
        gv (algebraMap (pdInfinityRing (A.map (algebraMap O k))) V₁ (algebraMap k (pdInfinityRing (A.map (algebraMap O k))) z)) = Ideal.Quotient.mk _ (algebraMap R V r)) ∧
      (∀ i, gv (algebraMap (pdInfinityRing (A.map (algebraMap O k))) V₁ (![traceFrobT (A.map (algebraMap O k)),traceFrobZ (A.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (algebraMap (pdInfinityRing W) V (![traceFrobT W,traceFrobZ W] i))) ∧
      (∀ i, gv (wr (![traceFrobT (A₂.map (algebraMap O k)),traceFrobZ (A₂.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (w.right.f PUnit.unit (![traceFrobT (A₂.map (algebraMap O R)),traceFrobZ (A₂.map (algebraMap O R))] i)))


    := by
  intro W B C D
  let E := A.map (algebraMap O k)
  let F := traceCurveExtension A R
  let G := traceCurveExtension A k
  obtain ⟨eq₂,_,_⟩ := transport_reference_diamond A₂ comm
  obtain ⟨eq,fa,fi⟩ := transport_reference_diamond A comm
  obtain ⟨cp',cd',hl,hk⟩ := transport_reference_open_base A comm sur nil b e d n₀ ov
  obtain ⟨V,JW,U,S,inst0,inst1,inst2,inst3,inst4,inst5,inst6,inst7,inst8,inst9,inst10,inst11,inst12,inst13,inst14,inst15,inst16,inst17,inst18,inst19,inst20,inst21,inst22,inst23,inst24,inst25,inst26,inst27,inst28,inst29,inst30,inst31,inst32,inst33,inst34,inst35,inst36,inst37,inst38,inst39,inst40,_⟩ := transport_reference_rings W B C D hl
  refine ⟨cp',cd',V,JW,U,S,inst0,inst1,inst2,inst3,inst4,inst5,inst6,inst7,inst8,inst9,inst10,inst11,inst12,inst13,inst14,inst15,inst16,inst17,inst18,inst19,inst20,inst21,inst22,inst23,inst24,inst25,inst26,inst27,inst28,inst29,inst30,inst31,inst32,inst33,inst34,inst35,inst36,inst37,inst38,inst39,inst40,?_⟩
  have hh := fa ((traceFrobY A * e)*d)
  have hg : (traceCurveExtension A k).affine ((traceFrobY A * e)*d) =
      ((traceFrobY E * G.affine e)*G.affine d) := by rw [map_mul,map_mul,(traceCurveExtension A k).y]
  have hf : (traceCurveExtension A R).affine ((traceFrobY A * e)*d) =
      ((traceFrobY W * C)*D) := by rw [map_mul,map_mul,(traceCurveExtension A R).y]
  rw [hg,hf] at hh
  obtain ⟨w,gu,gv,hw,reads⟩ := transport_reference_reduce_local24 (JW:=JW) (JW₁:=JW₁) (U:=U) (V:=V) (S:=S)
    g m hm hp hn W (A₂.map (algebraMap O R)) E (A₂.map (algebraMap O k)) eq eq₂ sur nil ker D B ((traceFrobY W * C)*D)
    (G.affine d) (G.infinity b) ((traceFrobY E * G.affine e)*G.affine d)
    (fa d) (fi b) hh C rfl hk wl wr wh wu wv
  exact ⟨w,gu,gv,hw,Q484.CrystalFull.torsorRealized24 (A₂.map (algebraMap O R)) w hw PUnit.unit PUnit.unit,reads⟩
#print axioms transport_reference_chart24
end Q484.Crystal

