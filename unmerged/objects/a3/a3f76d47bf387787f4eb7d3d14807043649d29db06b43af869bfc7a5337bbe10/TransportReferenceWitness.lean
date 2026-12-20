import Q484.CrystalFull.TransportReferenceChoose
import Q484.CrystalFull.TransportLiftSquareReferenceLayer
namespace Q484.Crystal
universe u
set_option maxHeartbeats 7500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true

def TransportReferenceChoice {R O k L : Type u} [CommRing R] [CommRing O] [CommRing k] [CommRing L]
    [Algebra O k] [Algebra O R] (β : O →+* L) (π : L →+* R)
    (A : WeierstrassCurve.Affine O) [A.IsElliptic]
    (b : pdInfinityRing A) (e d : A.CoordinateRing)
    {U₁ V₁ : Type u} [CommRing U₁] [CommRing V₁]
    [Algebra (A.map (algebraMap O k)).CoordinateRing U₁] [Algebra (pdInfinityRing (A.map (algebraMap O k))) V₁]
    (wl : (A.map (algebraMap O k)).CoordinateRing →+* U₁) (wr : pdInfinityRing (A.map (algebraMap O k)) →+* V₁)
    {I : Ideal R} (g : DividedPowers I) (p n : ℕ) : Prop :=
    ∃ M : {T // TransportReferenceValue g p n (A.map (algebraMap O R)) T},
    ∀ Q : Matrix (Fin 2) (Fin 2) R → Prop,
      TransportReferenceTest β π A (A.map (algebraMap O k)) b e d wl wr g p n Q → Q M.val
theorem transport_reference_witness {O k L : Type u} [CommRing O] [CommRing k] [CommRing L]
    [Algebra O k] {p : ℕ} (hp : p.Prime) (n : ℕ) (β : O →+* L)
    (sur₀ : Function.Surjective (algebraMap O k))
    (ker₀ : RingHom.ker (algebraMap O k) = Ideal.span {(p:O)})
    (A : WeierstrassCurve.Affine O) [A.IsElliptic]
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
    (wl : (A.map (algebraMap O k)).CoordinateRing →ₐ[k] U₁) (wr : pdInfinityRing (A.map (algebraMap O k)) →ₐ[k] V₁)
    (wh : pdAffineIntersection (A.map (algebraMap O k)) →ₐ[k] S₁)
    (wu : ∀ x, wh (algebraMap (A.map (algebraMap O k)).CoordinateRing (pdAffineIntersection (A.map (algebraMap O k))) x) = algebraMap U₁ S₁ (wl x))
    (wv : ∀ x, wh (traceTransportOverlapMap (A.map (algebraMap O k)) x) = algebraMap V₁ S₁ (wr x)) :

    let R := L ⧸ (Ideal.span {(p:L)})^(n+1)
    let π := Ideal.Quotient.mk ((Ideal.span {(p:L)})^(n+1))
    letI : Algebra O R := (π.comp β).toAlgebra
    let I := Ideal.span {(p:R)}
    ∀ g : DividedPowers I,
    TransportReferenceChoice β π A b e d wl.toRingHom wr.toRingHom g p (n+1) := by
  intro R π I g
  letI : Algebra O R := (π.comp β).toAlgebra
  exact transport_reference_choose β π A b e d wl.toRingHom wr.toRingHom g p (n+1)
    (transport_reference_layer (JW₁:=JW₁) hp n β sur₀ ker₀ A b e d n₀ ov wl wr wh wu wv g)
#print axioms transport_reference_witness
end Q484.Crystal
