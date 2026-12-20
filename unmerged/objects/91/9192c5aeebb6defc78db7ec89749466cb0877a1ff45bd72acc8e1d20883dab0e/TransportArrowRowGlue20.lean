import Q484.CrystalFull.TransportArrowRowFractions20
import Q484.CrystalFull.TransportArrowMergeBoundaryGlue20
namespace Q484.Crystal
open KaehlerDifferential
universe u
set_option maxHeartbeats 7500000
variable {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I}
    {W A : WeierstrassCurve.Affine R} [W.IsElliptic] [A.IsElliptic]

theorem transportArrowRowGlue20 {p n r : ℕ} [Fact p.Prime] (hpi : (p:R) ∈ I)
    (m' : R) (hm : I = Ideal.span {m'}) (hp : p.Prime) (hn : (p : R)^n = 0)
    (P : TraceFrobAction g (p^n) A W (p^r))
    {X Y Z : Type u} [CommRing X] [CommRing Y] [CommRing Z]
  [Algebra R X] [Algebra R Y] [Algebra R Z]
  [Algebra X Z] [Algebra Y Z] [IsScalarTower R X Z] [IsScalarTower R Y Z]

    {U V S : Type u} [CommRing U] [CommRing V] [CommRing S]
    [Algebra R U] [Algebra R V] [Algebra R S] [Algebra U S] [Algebra V S]
    [IsScalarTower R U S] [IsScalarTower R V S]
    {D E F D' E' F' D'' E'' F'' : Type u}
    {L : Type u} [CommRing L] [Algebra R L]
    [Algebra L X] [Algebra L Y] [Algebra L Z]
    [IsScalarTower R L X] [IsScalarTower R L Y] [IsScalarTower R L Z]
    [IsScalarTower L X Z] [IsScalarTower L Y Z]
    (c e : L) (hce : IsCoprime c e)
    [IsLocalization.Away c X] [IsLocalization.Away e Y]
    [IsLocalization.Away (c*e) Z] [IsLocalization.Away (algebraMap L Y c) Z]
    (a : PrimitiveCover R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) X Y Z D E F)
    (w : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) U V S D' E' F')
    (b : PrimitiveCover R U V S X Y Z D'' E'' F'')
    (i : D) (j : E) (k : D') (m : E') (v : D'') (t : E'')
    (ha : a.realized g (p^n)) (hw : w.realized g (p^n)) (hb : b.realized g (p^n))
    (hij : a.l i = a.r j)
    (x : Fin 2 → X) (y : Fin 2 → Y) (u : Fin 2 → U) (d : Fin 2 → V)
    (left : TransportChartFractions' I (p^r) x
      ![a.left.f i (traceFrobX A),a.left.f i (traceFrobY A)] u
      ![w.left.f k (traceFrobX W),w.left.f k (traceFrobY W)])
    (right : TransportChartFractions' I (p^r) y
      ![a.right.f j (traceFrobT A),a.right.f j (traceFrobZ A)] d
      ![w.right.f m (traceFrobT W),w.right.f m (traceFrobZ W)])
    (hl : ∀ l, Ideal.Quotient.mk (I.map (algebraMap R X)) (b.left.f v (u l)) =
      Ideal.Quotient.mk (I.map (algebraMap R X)) ((x l)^(p^r)))
    (hr : ∀ l, Ideal.Quotient.mk (I.map (algebraMap R Y)) (b.right.f t (d l)) =
      Ideal.Quotient.mk (I.map (algebraMap R Y)) ((y l)^(p^r))) :
    ∃ H : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
        X Y Z (ULift.{u} Bool) (ULift.{u} Bool) ((ULift.{u} Bool) ⊕ (ULift.{u} Bool)),
      sideAtlas20 H g (p^n) ∧ H.realized g (p^n) ∧
      H.left.f ⟨false⟩ = (a.left.f i).comp (P.cover.left.f P.start) ∧
      H.left.f ⟨true⟩ = (b.left.f v).comp (w.left.f k) ∧
      H.right.f ⟨false⟩ = (a.right.f j).comp (P.cover.right.f P.stop) ∧
      H.right.f ⟨true⟩ = (b.right.f t).comp (w.right.f m) ∧
      ∀ u : R × R,
      let z := ((traceTransportBasis W).vector u).val
      let old := (P.cover.compose a).oneMap (P.start,i) (P.stop,j) z
      let new := (w.compose b).oneMap (k,v) (m,t) z
      ∀ (s s' : X) (r r' : Y) (α α' : Ω[L⁄R]),
      algebraMap X Z s - algebraMap Y Z r = old.2 →
      KaehlerDifferential.map R R L X α = old.1.1 - KaehlerDifferential.D R X s →
      KaehlerDifferential.map R R L Y α = old.1.2 - KaehlerDifferential.D R Y r →
      algebraMap X Z s' - algebraMap Y Z r' = new.2 →
      KaehlerDifferential.map R R L X α' = new.1.1 - KaehlerDifferential.D R X s' →
      KaehlerDifferential.map R R L Y α' = new.1.2 - KaehlerDifferential.D R Y r' →
      ∃! f : L, algebraMap L X f = H.left.integral ⟨false⟩ ⟨true⟩ z.1.1 + s - s' ∧
        algebraMap L Y f = H.right.integral ⟨false⟩ ⟨true⟩ z.1.2 + r - r' ∧
        α' - α = KaehlerDifferential.D R L f := by
  obtain ⟨H,sides,real,al,wl,ar,wr,diff⟩ := transportArrowRowFractions20 (r:=r)
    hpi m' hm hp hn P a w b i j k m v t ha hw hb hij x y u d left right hl hr
  refine ⟨H,sides,real,al,wl,ar,wr,?_⟩
  intro vec z old new s s' r₀ r' α α'
  exact arrowMergeBoundaryGlue20 R c e hce old.1.1 new.1.1 old.1.2 new.1.2 old.2 new.2
    (H.left.integral ⟨false⟩ ⟨true⟩ z.1.1) s s'
    (H.right.integral ⟨false⟩ ⟨true⟩ z.1.2) r₀ r' α α' (diff vec)
#print axioms transportArrowRowGlue20
end Q484.Crystal
