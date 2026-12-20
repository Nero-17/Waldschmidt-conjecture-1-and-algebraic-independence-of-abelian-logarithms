import Q484.CrystalFull.TransportPowerKillSides20
import Q484.CrystalFull.TransportPowerKillComposite
import Q484.CrystalFull.TransportArrowOneReal20
import Q484.CrystalFull.TransportArrowMergeUniform20
namespace Q484.Crystal
universe u
set_option maxHeartbeats 7500000
variable {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I}
    {W A : WeierstrassCurve.Affine R} [W.IsElliptic] [A.IsElliptic] {q : ℕ}

private theorem pushPowerBoundary20 {U V : Type u} [CommRing U] [CommRing V]
    [Algebra R U] [Algebra R V] (f : V →ₐ[R] U) {x y : V}
    (h : Ideal.Quotient.mk (I.map (algebraMap R V)) y =
      Ideal.Quotient.mk (I.map (algebraMap R V)) (x^q)) :
    Ideal.Quotient.mk (I.map (algebraMap R U)) (f y) =
      Ideal.Quotient.mk (I.map (algebraMap R U)) ((f x)^q) := by
  simpa only [pow_zero,pow_one,zero_add] using
    trace_transport_frob_compose_power I q 0 1 f (f x) x y (by simp) (by simpa using h)

theorem transportArrowCompositeBoundary20 {p n : ℕ}
    (m' : R) (hm : I = Ideal.span {m'}) (hp : p.Prime) (hn : (p : R)^n = 0)
    (P : TraceFrobAction g (p^n) A W q)
    {X Y Z : Type u} [CommRing X] [CommRing Y] [CommRing Z]
  [Algebra R X] [Algebra R Y] [Algebra R Z]
  [Algebra X Z] [Algebra Y Z] [IsScalarTower R X Z] [IsScalarTower R Y Z]

    {U V S : Type u} [CommRing U] [CommRing V] [CommRing S]
    [Algebra R U] [Algebra R V] [Algebra R S] [Algebra U S] [Algebra V S]
    [IsScalarTower R U S] [IsScalarTower R V S]
    {D E F D' E' F' D'' E'' F'' : Type u}
    (a : PrimitiveCover R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) X Y Z D E F)
    (w : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) U V S D' E' F')
    (b : PrimitiveCover R U V S X Y Z D'' E'' F'')
    (i : D) (j : E) (k : D') (m : E') (v : D'') (t : E'')
    (ha : a.realized g (p^n)) (hw : w.realized g (p^n)) (hb : b.realized g (p^n))
    (h : TransportPowerCoordinates I A W q Z (a.left.f i) (a.right.f j)
      ((b.left.f v).comp (w.left.f k)) ((b.right.f t).comp (w.right.f m))) :
    ∃ H : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
        X Y Z (ULift.{u} Bool) (ULift.{u} Bool) ((ULift.{u} Bool) ⊕ (ULift.{u} Bool)),
      sideAtlas20 H g (p^n) ∧ H.realized g (p^n) ∧
      H.left.f ⟨false⟩ = (a.left.f i).comp (P.cover.left.f P.start) ∧
      H.left.f ⟨true⟩ = (b.left.f v).comp (w.left.f k) ∧
      H.right.f ⟨false⟩ = (a.right.f j).comp (P.cover.right.f P.stop) ∧
      H.right.f ⟨true⟩ = (b.right.f t).comp (w.right.f m) ∧
      ∀ u : R × R,
      let z := ((traceTransportBasis W).vector u).val
      (w.compose b).oneMap (k,v) (m,t) z - (P.cover.compose a).oneMap (P.start,i) (P.stop,j) z =
        kahlerTotalD R X Y Z (H.left.integral ⟨false⟩ ⟨true⟩ z.1.1,
          H.right.integral ⟨false⟩ ⟨true⟩ z.1.2) := by
  have affine (f : A.CoordinateRing →ₐ[R] X) :
      let π := Ideal.Quotient.mk (I.map (algebraMap R X))
      π ((f.comp (P.cover.left.f P.start)) (traceFrobX W)) = π ((f (traceFrobX A))^q) ∧
      π ((f.comp (P.cover.left.f P.start)) (traceFrobY W)) = π ((f (traceFrobY A))^q) := by
    simp only [AlgHom.comp_apply,(P.affine P.start).1,(P.affine P.start).2]
    exact ⟨pushPowerBoundary20 f P.start.property.2.1, pushPowerBoundary20 f P.start.property.2.2⟩
  have infinity (f : pdInfinityRing A →ₐ[R] Y) :
      let π := Ideal.Quotient.mk (I.map (algebraMap R Y))
      π ((f.comp (P.cover.right.f P.stop)) (traceFrobT W)) = π ((f (traceFrobT A))^q) ∧
      π ((f.comp (P.cover.right.f P.stop)) (traceFrobZ W)) = π ((f (traceFrobZ A))^q) := by
    simp only [AlgHom.comp_apply,(P.infinity P.stop).1,(P.infinity P.stop).2]
    exact ⟨pushPowerBoundary20 f P.stop.property.2.1, pushPowerBoundary20 f P.stop.property.2.2⟩
  obtain ⟨H,sides,real,al,wl,ar,wr⟩ := transportPowerKillSides20 (Z := Z) W g m' hm hp hn q
    (a.left.f i (traceFrobX A)) (a.left.f i (traceFrobY A))
    (a.right.f j (traceFrobT A)) (a.right.f j (traceFrobZ A)) h.1 h.2.1
    _ ((b.left.f v).comp (w.left.f k)) _ ((b.right.f t).comp (w.right.f m))
    (affine _) h.2.2.1 (infinity _) h.2.2.2
  refine ⟨H,sides,real,al,wl,ar,wr,?_⟩
  intro u z
  letI := trace_transport_overlap_localization W
  have e₀ := trace_transport_one_real20 P.cover a H P.start P.stop i j ⟨false⟩ ⟨false⟩
    P.real ha real (fun x => DFunLike.congr_fun al x) (fun y => DFunLike.congr_fun ar y)
    W (traceFrobY W) (traceFrobZ W) z
  have e₁ := trace_transport_one_real20 w b H k m v t ⟨true⟩ ⟨true⟩
    hw hb real (fun x => DFunLike.congr_fun wl x) (fun y => DFunLike.congr_fun wr y)
    W (traceFrobY W) (traceFrobZ W) z
  rw [← e₀,← e₁]
  exact H.change_lift ⟨false⟩ ⟨false⟩ ⟨true⟩ ⟨true⟩ z.1.1 z.1.2 z.2
    ((traceTransportBasis W).vector u).property
#print axioms transportArrowCompositeBoundary20
end Q484.Crystal


