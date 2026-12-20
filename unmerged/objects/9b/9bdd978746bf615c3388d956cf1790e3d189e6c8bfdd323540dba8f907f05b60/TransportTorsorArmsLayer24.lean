import Q484.CrystalFull.TransportTorsorArmsFromReads24
import Q484.CrystalFull.TransportTorsorDiamond24
namespace Q484.CrystalFull
open Q484.Crystal

set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency true
theorem torsorArmsLayer24 {R : Type} [CommRing R] {p n : ℕ} (hp : p.Prime)
    (hn : (p:R)^n = 0) {I : Ideal R} (g : DividedPowers I) (hm : I = Ideal.span {(p:R)})
    {O k : Type} [CommRing O] [CommRing k] [Finite k] [Algebra O R] [Algebra O k]
    {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    (ρ : traceTransportBall K →+* R) (f : O →+* traceTransportBall K)
    (hρ : ∀ z, algebraMap O R z = ρ (f z))
    (hπ : Function.Surjective (algebraMap O k))
    (hk : RingHom.ker (algebraMap O k) = Ideal.span {(p:O)})
    (A : WeierstrassCurve.Affine O) [A.IsElliptic]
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
      (∀ z : O,
        gu (algebraMap (A.map (algebraMap O k)).CoordinateRing U₁ (algebraMap k (A.map (algebraMap O k)).CoordinateRing (algebraMap O k z))) = Ideal.Quotient.mk _ (algebraMap R U (ρ (f z)))) →
      (∀ i, gu (algebraMap (A.map (algebraMap O k)).CoordinateRing U₁ (![traceFrobX (A.map (algebraMap O k)),traceFrobY (A.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (algebraMap W.CoordinateRing U (![traceFrobX W,traceFrobY W] i))) →
      (∀ i, gu (wl (![traceFrobX (A.map (algebraMap O k)),traceFrobY (A.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (l (![traceFrobX (A.map (algebraMap O R)),traceFrobY (A.map (algebraMap O R))] i))) →
      (∀ z : O,
        gv (algebraMap (pdInfinityRing (A.map (algebraMap O k))) V₁ (algebraMap k (pdInfinityRing (A.map (algebraMap O k))) (algebraMap O k z))) = Ideal.Quotient.mk _ (algebraMap R V (ρ (f z)))) →
      (∀ i, gv (algebraMap (pdInfinityRing (A.map (algebraMap O k))) V₁ (![traceFrobT (A.map (algebraMap O k)),traceFrobZ (A.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (algebraMap (pdInfinityRing W) V (![traceFrobT W,traceFrobZ W] i))) →
      (∀ i, gv (wr (![traceFrobT (A.map (algebraMap O k)),traceFrobZ (A.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (t (![traceFrobT (A.map (algebraMap O R)),traceFrobZ (A.map (algebraMap O R))] i))) →
      let L := (Ideal.Quotient.mkₐ R (I.map (algebraMap R U))).comp l
      let HH := (Ideal.Quotient.mkₐ R (I.map (algebraMap R V))).comp t
      torsorArm23 (I:=I) (W:=W) (W₀:=W) (traceFrobZ W) B (traceFrobY W * C) D L HH q u₁ v H H X ∧
      torsorArm23 (I:=I) (W:=W) (W₀:=W) (traceFrobZ W) B (traceFrobY W * C) D L HH q u₂ v Z' Z Y₂) :
    torsorArmsAt24 I q (A.map (algebraMap O R)) H Z Z' u₁ u₂ v X Y₂ := by
  obtain ⟨j,comm,sur,nil,ker⟩ := transport_reference_diamond24 (algebraMap O R)
    (algebraMap O k) hπ p n hk (by rw [pow_succ, hn, zero_mul])
  letI : Algebra k (R ⧸ Ideal.span {(p:R)}) := j.toAlgebra
  refine torsorArmsFromReads24 (K:=R ⧸ Ideal.span {(p:R)}) (JW₁:=JW₁)
    g (p:R) hm hp hn A comm sur nil (ker.trans hm.ge) b e d n₀ ov wl wr wh wu wv
    q H Z Z' u₁ u₂ v X Y₂ ?_
  intro W B C D U V _ _ _ _ _ _ l t gu gv a₁ a₂ a₃ b₁ b₂ b₃
  refine arms l t gu gv ?_ a₂ a₃ ?_ b₂ b₃
  · intro z
    rw [← hρ z]
    exact a₁ _ _ (comm z)
  · intro z
    rw [← hρ z]
    exact b₁ _ _ (comm z)
#print axioms torsorArmsLayer24
end Q484.CrystalFull
