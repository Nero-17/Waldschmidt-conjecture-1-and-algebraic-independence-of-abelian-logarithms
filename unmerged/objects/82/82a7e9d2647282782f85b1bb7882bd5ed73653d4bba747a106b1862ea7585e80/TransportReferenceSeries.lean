import Q484.CrystalFull.TransportReferenceWitness
import Q484.CrystalFull.TransportLiftDoubleActual
namespace Q484.Crystal
universe u
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
theorem transport_reference_series {K : Type u} [NormedField K] [CompleteSpace K] [CharZero K] [IsUltrametricDist K]
    {O k : Type u} [CommRing O] [CommRing k] [Algebra O k] {p : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
    (β : O →+* traceTransportBall K)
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

    let W := A.map β
    ∃ Z : ∀ n : ℕ,
      let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
      {T : Matrix (Fin 2) (Fin 2) (traceTransportBall K ⧸ J) //
        TransportReferenceValue (traceTransportPadicPD p _) p (n+1)
          (W.map (Ideal.Quotient.mk J)) T},
    ∀ n : ℕ,
      let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
      let R := traceTransportBall K ⧸ J
      let π := Ideal.Quotient.mk J
      letI : Algebra O R := (π.comp β).toAlgebra
      let g := traceTransportPadicPD p R
      ∀ Q : Matrix (Fin 2) (Fin 2) R → Prop,
      TransportReferenceTest β π A (A.map (algebraMap O k)) b e d wl.toRingHom wr.toRingHom g p (n+1) Q →
      Q (Z n).val := by
  intro W
  have localChoice : ∀ n : ℕ, ∃ z :
      let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
      {T : Matrix (Fin 2) (Fin 2) (traceTransportBall K ⧸ J) //
        TransportReferenceValue (traceTransportPadicPD p _) p (n+1)
          (W.map (Ideal.Quotient.mk J)) T},

      let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
      let R := traceTransportBall K ⧸ J
      let π := Ideal.Quotient.mk J
      letI : Algebra O R := (π.comp β).toAlgebra
      let g := traceTransportPadicPD p R
      ∀ Q : Matrix (Fin 2) (Fin 2) R → Prop,
      TransportReferenceTest β π A (A.map (algebraMap O k)) b e d wl.toRingHom wr.toRingHom g p (n+1) Q →
      Q z.val := by
    intro n
    let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
    let π := Ideal.Quotient.mk J
    letI : Algebra O (traceTransportBall K ⧸ J) := (π.comp β).toAlgebra
    have hh : W.map π = A.map (algebraMap O (traceTransportBall K ⧸ J)) := by
      unfold W WeierstrassCurve.Affine.map
      rw [WeierstrassCurve.map_map]
      rfl
    have aux (U : WeierstrassCurve.Affine (traceTransportBall K ⧸ J)) [U.IsElliptic]
        (hU : U = A.map (algebraMap O (traceTransportBall K ⧸ J))) :
        ∃ z : {T // TransportReferenceValue (traceTransportPadicPD p _) p (n+1) U T},
          ∀ Q : Matrix (Fin 2) (Fin 2) (traceTransportBall K ⧸ J) → Prop,
          TransportReferenceTest β π A (A.map (algebraMap O k)) b e d wl.toRingHom wr.toRingHom
            (traceTransportPadicPD p _) p (n+1) Q → Q z.val := by
      subst U
      exact transport_reference_witness (JW₁:=JW₁) (Fact.out : p.Prime) n β sur₀ ker₀ A b e d n₀ ov wl wr wh wu wv
        (traceTransportPadicPD p _)
    exact aux _ hh
  exact ⟨fun n => (localChoice n).choose, fun n => (localChoice n).choose_spec⟩
#print axioms transport_reference_series
end Q484.Crystal
