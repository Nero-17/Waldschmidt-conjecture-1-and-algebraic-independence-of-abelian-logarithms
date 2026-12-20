import Q484.CrystalFull.TransportTorsorChart24
import Q484.CrystalFull.TransportTorsorArmsElim24
import Q484.CrystalFull.TransportTorsorRealized24
import Q484.CrystalFull.TransportPowerKillLevel
import Q484.CrystalFull.TransportPowerKillRings
import Q484.CrystalFull.TransportLiftSquareFactor
import Q484.CrystalFull.TransportPowerKillTwin
import Q484.CrystalFull.TransportLiftSquareHenselCharts
namespace Q484.CrystalFull
open Q484.Crystal

set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency true
variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
theorem torsorArmsFromReads24 {I : Ideal R} (g : DividedPowers I) (m : R)
    (hm : I = Ideal.span {m}) {p n : ℕ} (hp : p.Prime) (hn : (p:R)^n = 0)

    {O k : Type} [CommRing O] [CommRing k] [Algebra O R] [Algebra O k] [Algebra k K]
    (A : WeierstrassCurve.Affine O) [A.IsElliptic]
    (comm : ∀ z, algebraMap k K (algebraMap O k z) = algebraMap R K (algebraMap O R z))
    (sur : Function.Surjective (algebraMap R K))
    (nil : ∀ z, algebraMap R K z = 0 → IsNilpotent z)
    (ker : RingHom.ker (algebraMap R K) ≤ I)
    (b : pdInfinityRing A) (e d : A.CoordinateRing) (n₀ : ℕ)
    (ov : ReferenceOpen (A.map (algebraMap O k)) ((traceCurveExtension A k).infinity b)
      ((traceCurveExtension A k).affine e) ((traceCurveExtension A k).affine d) n₀)
   {V₁ JW₁ U₁ S₁ : Type} [CommRing V₁] [CommRing JW₁]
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
    (wl : (A.map (algebraMap O k)).CoordinateRing →ₐ[k] U₁) (wr : pdInfinityRing (A.map (algebraMap O k)) →ₐ[k] V₁)
    (wh : pdAffineIntersection (A.map (algebraMap O k)) →ₐ[k] S₁)
    (wu : ∀ x, wh (algebraMap (A.map (algebraMap O k)).CoordinateRing (pdAffineIntersection (A.map (algebraMap O k))) x) = algebraMap U₁ S₁ (wl x))
    (wv : ∀ x, wh (traceTransportOverlapMap (A.map (algebraMap O k)) x) = algebraMap V₁ S₁ (wr x)) 
    (q : ℕ) (H Z Z' : WeierstrassCurve.Affine R)
    [H.IsElliptic] [Z.IsElliptic] [Z'.IsElliptic]
    (u₁ u₂ v : Fin 4 → MvPolynomial (Fin 2) R)
    (X Y₂ : Matrix (Fin 2) (Fin 2) R)
    (arms :
      let W := A.map (algebraMap O R)
      let B := (traceCurveExtension A R).infinity b
      let C := (traceCurveExtension A R).affine e
      let D := (traceCurveExtension A R).affine d
      ∀ {U V : Type} [CommRing U] [CommRing V] [Algebra R U] [Algebra R V]
        [Algebra W.CoordinateRing U] [Algebra (pdInfinityRing W) V]
        (l : W.CoordinateRing →ₐ[R] U) (t : pdInfinityRing W →ₐ[R] V)
        (gu : U₁ →+* U ⧸ I.map (algebraMap R U)) (gv : V₁ →+* V ⧸ I.map (algebraMap R V)),
      (∀ z r, algebraMap k K z = algebraMap R K r →
        gu (algebraMap (A.map (algebraMap O k)).CoordinateRing U₁ (algebraMap k (A.map (algebraMap O k)).CoordinateRing z)) = Ideal.Quotient.mk _ (algebraMap R U r)) →
      (∀ i, gu (algebraMap (A.map (algebraMap O k)).CoordinateRing U₁ (![traceFrobX (A.map (algebraMap O k)),traceFrobY (A.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (algebraMap W.CoordinateRing U (![traceFrobX W,traceFrobY W] i))) →
      (∀ i, gu (wl (![traceFrobX (A.map (algebraMap O k)),traceFrobY (A.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (l (![traceFrobX (A.map (algebraMap O R)),traceFrobY (A.map (algebraMap O R))] i))) →
      (∀ z r, algebraMap k K z = algebraMap R K r →
        gv (algebraMap (pdInfinityRing (A.map (algebraMap O k))) V₁ (algebraMap k (pdInfinityRing (A.map (algebraMap O k))) z)) = Ideal.Quotient.mk _ (algebraMap R V r)) →
      (∀ i, gv (algebraMap (pdInfinityRing (A.map (algebraMap O k))) V₁ (![traceFrobT (A.map (algebraMap O k)),traceFrobZ (A.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (algebraMap (pdInfinityRing W) V (![traceFrobT W,traceFrobZ W] i))) →
      (∀ i, gv (wr (![traceFrobT (A.map (algebraMap O k)),traceFrobZ (A.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (t (![traceFrobT (A.map (algebraMap O R)),traceFrobZ (A.map (algebraMap O R))] i))) →
      let L := (Ideal.Quotient.mkₐ R (I.map (algebraMap R U))).comp l
      let HH := (Ideal.Quotient.mkₐ R (I.map (algebraMap R V))).comp t
      torsorArm23 (I:=I) (W:=W) (W₀:=W) (traceFrobZ W) B (traceFrobY W * C) D L HH q u₁ v H H X ∧
      torsorArm23 (I:=I) (W:=W) (W₀:=W) (traceFrobZ W) B (traceFrobY W * C) D L HH q u₂ v Z' Z Y₂) :
    torsorArmsAt24 I q (A.map (algebraMap O R)) H Z Z' u₁ u₂ v X Y₂ := by
  let W := A.map (algebraMap O R)
  let B := (traceCurveExtension A R).infinity b
  let C := (traceCurveExtension A R).affine e
  let D := (traceCurveExtension A R).affine d
  let E := A.map (algebraMap O k)
  let F := traceCurveExtension A R
  let G := traceCurveExtension A k
  obtain ⟨eq₂,_,_⟩ := transport_reference_diamond A comm
  obtain ⟨eq,fa,fi⟩ := transport_reference_diamond A comm
  obtain ⟨cp',cd',hl,hk⟩ := transport_reference_open_base A comm sur nil b e d n₀ ov
  obtain ⟨V,JW,U,S,inst0,inst1,inst2,inst3,inst4,inst5,inst6,inst7,inst8,inst9,inst10,inst11,inst12,inst13,inst14,inst15,inst16,inst17,inst18,inst19,inst20,inst21,inst22,inst23,inst24,inst25,inst26,inst27,inst28,inst29,inst30,inst31,inst32,inst33,inst34,inst35,inst36,inst37,inst38,inst39,inst40,_⟩ := transport_reference_rings W B C D hl

  have hh := fa ((traceFrobY A * e)*d)
  have hg : (traceCurveExtension A k).affine ((traceFrobY A * e)*d) =
      ((traceFrobY E * G.affine e)*G.affine d) := by rw [map_mul,map_mul,(traceCurveExtension A k).y]
  have hf : (traceCurveExtension A R).affine ((traceFrobY A * e)*d) =
      ((traceFrobY W * C)*D) := by rw [map_mul,map_mul,(traceCurveExtension A R).y]
  rw [hg,hf] at hh
  obtain ⟨w,gu,gv,hw,reads⟩ := transport_reference_reduce_local24 (JW:=JW) (JW₁:=JW₁) (U:=U) (V:=V) (S:=S)
    g m hm hp hn W (A.map (algebraMap O R)) E (A.map (algebraMap O k)) eq eq₂ sur nil ker D B ((traceFrobY W * C)*D)
    (G.affine d) (G.infinity b) ((traceFrobY E * G.affine e)*G.affine d)
    (fa d) (fi b) hh C rfl hk wl wr wh wu wv
  obtain ⟨a₁,a₂,a₃,b₁,b₂,b₃⟩ := reads
  obtain ⟨x,y⟩ := arms (w.left.f PUnit.unit) (w.right.f PUnit.unit) gu gv a₁ a₂ a₃ b₁ b₂ b₃
  letI := trace_transport_overlap_localization W
  intro result useArms
  exact useArms (JW:=JW) (S:=S) (traceFrobZ W) B (traceFrobY W * C) D cp' cd' _ _
    (torsorRealized24 W w hw PUnit.unit PUnit.unit) x y
#print axioms torsorArmsFromReads24
end Q484.CrystalFull
