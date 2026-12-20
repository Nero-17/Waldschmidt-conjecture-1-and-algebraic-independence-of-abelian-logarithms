import Q484.CrystalFull.TransportTorsorAutoLevel24
import Q484.CrystalFull.TransportTorsorRealized24
import Q484.CrystalFull.TransportTorsorDiamond24
namespace Q484.Crystal
open Q484.CrystalFull
universe u
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency true

section
variable {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
theorem transport_reference_chart_base24 {I : Ideal R} (g : DividedPowers I) (m : R)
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
      (∀ z : O,
        gu (algebraMap (A.map (algebraMap O k)).CoordinateRing U₁ (algebraMap k (A.map (algebraMap O k)).CoordinateRing (algebraMap O k z))) = Ideal.Quotient.mk _ (algebraMap R U (algebraMap O R z))) ∧
      (∀ i, gu (algebraMap (A.map (algebraMap O k)).CoordinateRing U₁ (![traceFrobX (A.map (algebraMap O k)),traceFrobY (A.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (algebraMap W.CoordinateRing U (![traceFrobX W,traceFrobY W] i))) ∧
      (∀ i, gu (wl (![traceFrobX (A₂.map (algebraMap O k)),traceFrobY (A₂.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (w.left.f PUnit.unit (![traceFrobX (A₂.map (algebraMap O R)),traceFrobY (A₂.map (algebraMap O R))] i))) ∧
      (∀ z : O,
        gv (algebraMap (pdInfinityRing (A.map (algebraMap O k))) V₁ (algebraMap k (pdInfinityRing (A.map (algebraMap O k))) (algebraMap O k z))) = Ideal.Quotient.mk _ (algebraMap R V (algebraMap O R z))) ∧
      (∀ i, gv (algebraMap (pdInfinityRing (A.map (algebraMap O k))) V₁ (![traceFrobT (A.map (algebraMap O k)),traceFrobZ (A.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (algebraMap (pdInfinityRing W) V (![traceFrobT W,traceFrobZ W] i))) ∧
      (∀ i, gv (wr (![traceFrobT (A₂.map (algebraMap O k)),traceFrobZ (A₂.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (w.right.f PUnit.unit (![traceFrobT (A₂.map (algebraMap O R)),traceFrobZ (A₂.map (algebraMap O R))] i)))


    := by
  intro W B C D
  have h :=
    transport_reference_auto_level24 (K:=K) (JW₁:=JW₁) g m hm hp
      hn A A₂ comm sur nil ker b e d n₀ ov wl wr wh wu wv
  refine And.imp_right (fun h => ?_) h
  refine And.imp_right (fun h => ?_) h
  refine Exists.imp (fun V h => ?_) h
  refine Exists.imp (fun JW h => ?_) h
  refine Exists.imp (fun U h => ?_) h
  refine Exists.imp (fun S h => ?_) h
  refine Exists.imp (fun inst0 h => ?_) h
  refine Exists.imp (fun inst1 h => ?_) h
  refine Exists.imp (fun inst2 h => ?_) h
  refine Exists.imp (fun inst3 h => ?_) h
  refine Exists.imp (fun inst4 h => ?_) h
  refine Exists.imp (fun inst5 h => ?_) h
  refine Exists.imp (fun inst6 h => ?_) h
  refine Exists.imp (fun inst7 h => ?_) h
  refine Exists.imp (fun inst8 h => ?_) h
  refine Exists.imp (fun inst9 h => ?_) h
  refine Exists.imp (fun inst10 h => ?_) h
  refine Exists.imp (fun inst11 h => ?_) h
  refine Exists.imp (fun inst12 h => ?_) h
  refine Exists.imp (fun inst13 h => ?_) h
  refine Exists.imp (fun inst14 h => ?_) h
  refine Exists.imp (fun inst15 h => ?_) h
  refine Exists.imp (fun inst16 h => ?_) h
  refine Exists.imp (fun inst17 h => ?_) h
  refine Exists.imp (fun inst18 h => ?_) h
  refine Exists.imp (fun inst19 h => ?_) h
  refine Exists.imp (fun inst20 h => ?_) h
  refine Exists.imp (fun inst21 h => ?_) h
  refine Exists.imp (fun inst22 h => ?_) h
  refine Exists.imp (fun inst23 h => ?_) h
  refine Exists.imp (fun inst24 h => ?_) h
  refine Exists.imp (fun inst25 h => ?_) h
  refine Exists.imp (fun inst26 h => ?_) h
  refine Exists.imp (fun inst27 h => ?_) h
  refine Exists.imp (fun inst28 h => ?_) h
  refine Exists.imp (fun inst29 h => ?_) h
  refine Exists.imp (fun inst30 h => ?_) h
  refine Exists.imp (fun inst31 h => ?_) h
  refine Exists.imp (fun inst32 h => ?_) h
  refine Exists.imp (fun inst33 h => ?_) h
  refine Exists.imp (fun inst34 h => ?_) h
  refine Exists.imp (fun inst35 h => ?_) h
  refine Exists.imp (fun inst36 h => ?_) h
  refine Exists.imp (fun inst37 h => ?_) h
  refine Exists.imp (fun inst38 h => ?_) h
  refine Exists.imp (fun inst39 h => ?_) h
  refine Exists.imp (fun inst40 h => ?_) h
  refine Exists.imp (fun w h => ?_) h
  refine Exists.imp (fun gu h => ?_) h
  refine Exists.imp (fun gv h => ?_) h
  obtain ⟨hw,hu,hux,huy,hv,hvx,hvy⟩ := h
  exact ⟨hw,torsorRealized24 (A₂.map (algebraMap O R)) w hw PUnit.unit PUnit.unit,fun z => hu _ _ (comm z),hux,huy,
    fun z => hv _ _ (comm z),hvx,hvy⟩
#print axioms transport_reference_chart_base24
theorem transport_reference_chart_quotient24 {I : Ideal R} (g : DividedPowers I) {p n : ℕ}
    (hm : I = Ideal.span {(p:R)}) (hp : p.Prime) (hn : (p:R)^n = 0)

    {O k : Type u} [CommRing O] [CommRing k] [Algebra O R] [Algebra O k]
    (A : WeierstrassCurve.Affine O) [A.IsElliptic] (A₂ : WeierstrassCurve.Affine O) [A₂.IsElliptic]
    (hπ : Function.Surjective (algebraMap O k))
    (hk : RingHom.ker (algebraMap O k) = Ideal.span {(p : O)})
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
      (∀ z : O,
        gu (algebraMap (A.map (algebraMap O k)).CoordinateRing U₁ (algebraMap k (A.map (algebraMap O k)).CoordinateRing (algebraMap O k z))) = Ideal.Quotient.mk _ (algebraMap R U (algebraMap O R z))) ∧
      (∀ i, gu (algebraMap (A.map (algebraMap O k)).CoordinateRing U₁ (![traceFrobX (A.map (algebraMap O k)),traceFrobY (A.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (algebraMap W.CoordinateRing U (![traceFrobX W,traceFrobY W] i))) ∧
      (∀ i, gu (wl (![traceFrobX (A₂.map (algebraMap O k)),traceFrobY (A₂.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (w.left.f PUnit.unit (![traceFrobX (A₂.map (algebraMap O R)),traceFrobY (A₂.map (algebraMap O R))] i))) ∧
      (∀ z : O,
        gv (algebraMap (pdInfinityRing (A.map (algebraMap O k))) V₁ (algebraMap k (pdInfinityRing (A.map (algebraMap O k))) (algebraMap O k z))) = Ideal.Quotient.mk _ (algebraMap R V (algebraMap O R z))) ∧
      (∀ i, gv (algebraMap (pdInfinityRing (A.map (algebraMap O k))) V₁ (![traceFrobT (A.map (algebraMap O k)),traceFrobZ (A.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (algebraMap (pdInfinityRing W) V (![traceFrobT W,traceFrobZ W] i))) ∧
      (∀ i, gv (wr (![traceFrobT (A₂.map (algebraMap O k)),traceFrobZ (A₂.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (w.right.f PUnit.unit (![traceFrobT (A₂.map (algebraMap O R)),traceFrobZ (A₂.map (algebraMap O R))] i)))


    := by
  obtain ⟨t,comm,sur,nil,ker⟩ := transport_reference_diamond24 (algebraMap O R) (algebraMap O k)
    hπ p n hk (by rw [pow_succ,hn,zero_mul])
  letI : Algebra k (R ⧸ Ideal.span {(p:R)}) := t.toAlgebra
  exact transport_reference_chart_base24 (K:=R ⧸ Ideal.span {(p:R)}) (JW₁:=JW₁)
    g (p:R) hm hp hn A A₂ comm sur nil (ker.trans hm.ge) b e d n₀ ov wl wr wh wu wv
#print axioms transport_reference_chart_quotient24
end

theorem transport_reference_ball_chart24 {K O k : Type u} [NormedField K]
    [IsUltrametricDist K] [CharZero K] [CommRing O] [Field k] [Algebra O k]
    {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] (traceTransportBall K)]
    (hπ : Function.Surjective (algebraMap O k)) (n : ℕ)
    (hk : RingHom.ker (algebraMap O k) = Ideal.span {(p : O)})
    (f : O →+* traceTransportBall K)
    (A : WeierstrassCurve.Affine O) [A.IsElliptic] (A₂ : WeierstrassCurve.Affine O) [A₂.IsElliptic]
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

    let J := (Ideal.span {(p : traceTransportBall K)})^(n+1)
    let R := traceTransportBall K ⧸ J
    let ρ := Ideal.Quotient.mk J
    letI : Algebra O R := (ρ.comp f).toAlgebra
    let I := Ideal.span {(p : R)}
    let g := traceTransportPadicPD p R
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
      w.realized g (p^(n+1)) ∧
      (let T := A₂.map (algebraMap O R)
       let L := (Ideal.Quotient.mkₐ R (I.map (algebraMap R U))).comp (w.left.f PUnit.unit)
       let H := (Ideal.Quotient.mkₐ R (I.map (algebraMap R V))).comp (w.right.f PUnit.unit)
       let x := fun z => Q484.CrystalFull.torsorResidue22 R I U S (L z)
       let t := fun z => Q484.CrystalFull.torsorResidue22 R I V S (H z)
       t (traceFrobT T) = x (traceFrobX T) * t (traceFrobZ T) ∧
         x (traceFrobY T) * t (traceFrobZ T) = 1) ∧
      (∀ z : O,
        gu (algebraMap (A.map (algebraMap O k)).CoordinateRing U₁ (algebraMap k (A.map (algebraMap O k)).CoordinateRing (algebraMap O k z))) = Ideal.Quotient.mk _ (algebraMap R U (ρ (f z)))) ∧
      (∀ i, gu (algebraMap (A.map (algebraMap O k)).CoordinateRing U₁ (![traceFrobX (A.map (algebraMap O k)),traceFrobY (A.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (algebraMap W.CoordinateRing U (![traceFrobX W,traceFrobY W] i))) ∧
      (∀ i, gu (wl (![traceFrobX (A₂.map (algebraMap O k)),traceFrobY (A₂.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (w.left.f PUnit.unit (![traceFrobX (A₂.map (algebraMap O R)),traceFrobY (A₂.map (algebraMap O R))] i))) ∧
      (∀ z : O,
        gv (algebraMap (pdInfinityRing (A.map (algebraMap O k))) V₁ (algebraMap k (pdInfinityRing (A.map (algebraMap O k))) (algebraMap O k z))) = Ideal.Quotient.mk _ (algebraMap R V (ρ (f z)))) ∧
      (∀ i, gv (algebraMap (pdInfinityRing (A.map (algebraMap O k))) V₁ (![traceFrobT (A.map (algebraMap O k)),traceFrobZ (A.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (algebraMap (pdInfinityRing W) V (![traceFrobT W,traceFrobZ W] i))) ∧
      (∀ i, gv (wr (![traceFrobT (A₂.map (algebraMap O k)),traceFrobZ (A₂.map (algebraMap O k))] i)) =
        Ideal.Quotient.mk _ (w.right.f PUnit.unit (![traceFrobT (A₂.map (algebraMap O R)),traceFrobZ (A₂.map (algebraMap O R))] i)))


    := by
  intro J R ρ I g W B C D
  letI : Algebra O R := (ρ.comp f).toAlgebra
  have hn := (transport_reference_ball_diamond24 (algebraMap O k) hπ p n hk f).1
  exact transport_reference_chart_quotient24 (R:=R) (O:=O) (k:=k) (p:=p) (n:=n+1)
    (V₁:=V₁) (JW₁:=JW₁) (U₁:=U₁) (S₁:=S₁) g rfl (Fact.out : p.Prime)
    hn A A₂ hπ hk b e d n₀ ov wl wr wh wu wv
#print axioms transport_reference_ball_chart24
end Q484.Crystal

