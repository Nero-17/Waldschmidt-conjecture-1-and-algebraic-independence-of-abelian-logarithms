import Q484.CrystalFull.TransportArrowDiagram
import Q484.CrystalFull.TransportPowerKillComposite
namespace Q484.Crystal
universe u
set_option maxHeartbeats 7500000
variable {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I}
    {W A : WeierstrassCurve.Affine R} [W.IsElliptic] [A.IsElliptic] {q : ℕ}

private theorem arrowPushPower20 {U V : Type u} [CommRing U] [CommRing V]
    [Algebra R U] [Algebra R V] (f : V →ₐ[R] U) {x y : V}
    (h : Ideal.Quotient.mk (I.map (algebraMap R V)) y =
      Ideal.Quotient.mk (I.map (algebraMap R V)) (x^q)) :
    Ideal.Quotient.mk (I.map (algebraMap R U)) (f y) =
      Ideal.Quotient.mk (I.map (algebraMap R U)) ((f x)^q) := by
  simpa only [pow_zero,pow_one,zero_add] using
    trace_transport_frob_compose_power I q 0 1 f (f x) x y (by simp) (by simpa using h)

theorem TransportArrowDiagram.ofCoordinates20 {p n : ℕ}
    (m' : R) (hm : I = Ideal.span {m'}) (hp : p.Prime) (hn : (p : R)^n = 0)
    (P : TraceFrobAction g (p^n) A W q) {A₀ W₀ : WeierstrassCurve.Affine R} [A₀.IsElliptic] [W₀.IsElliptic]
    (P₀ : TraceFrobAction g (p^n) A₀ W₀ q) (D₁ D₂ : Matrix (Fin 2) (Fin 2) R)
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
    (mid : (R × R) ≃ₗ[R] (curveCech R U V S).homology)
    (last : (R × R) ≃ₗ[R] (curveCech R X Y Z).homology)

    {D₀ E₀ F₀ D₁' E₁' F₁' : Type u}
    (a₀ : PrimitiveCover R A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀) X Y Z D₀ E₀ F₀)
    (w₀ : PrimitiveCover R W₀.CoordinateRing (pdInfinityRing W₀) (pdAffineIntersection W₀) U V S D₁' E₁' F₁')
    (i₀ : D₀) (j₀ : E₀) (k₀ : D₁') (m₀ : E₁')
    (ha₀ : a₀.realized g (p^n)) (hw₀ : w₀.realized g (p^n))
    (idA : transportLiftMatrix (traceTransportBasis A₀).equiv last (a₀.homologyMap i₀ j₀) = 1)
    (idW : transportLiftMatrix (traceTransportBasis W₀).equiv mid (w₀.homologyMap k₀ m₀) = 1)
    (matA : transportLiftMatrix (traceTransportBasis A).equiv last (a.homologyMap i j) = D₁)
    (matW : transportLiftMatrix (traceTransportBasis W).equiv mid (w.homologyMap k m) = D₂) 
    (h : TransportPowerCoordinates I A W q Z (a.left.f i) (a.right.f j)
      ((b.left.f v).comp (w.left.f k)) ((b.right.f t).comp (w.right.f m)))
    (h₀ : TransportPowerCoordinates I A₀ W₀ q Z (a₀.left.f i₀) (a₀.right.f j₀)
      ((b.left.f v).comp (w₀.left.f k₀)) ((b.right.f t).comp (w₀.right.f m₀))) :
    TransportArrowDiagram P P₀ D₁ D₂ := by
  have affine (f : A.CoordinateRing →ₐ[R] X) :
      let π := Ideal.Quotient.mk (I.map (algebraMap R X))
      π ((f.comp (P.cover.left.f P.start)) (traceFrobX W)) = π ((f (traceFrobX A))^q) ∧
      π ((f.comp (P.cover.left.f P.start)) (traceFrobY W)) = π ((f (traceFrobY A))^q) := by
    simp only [AlgHom.comp_apply,(P.affine P.start).1,(P.affine P.start).2]
    exact ⟨arrowPushPower20 f P.start.property.2.1, arrowPushPower20 f P.start.property.2.2⟩
  have infinity (f : pdInfinityRing A →ₐ[R] Y) :
      let π := Ideal.Quotient.mk (I.map (algebraMap R Y))
      π ((f.comp (P.cover.right.f P.stop)) (traceFrobT W)) = π ((f (traceFrobT A))^q) ∧
      π ((f.comp (P.cover.right.f P.stop)) (traceFrobZ W)) = π ((f (traceFrobZ A))^q) := by
    simp only [AlgHom.comp_apply,(P.infinity P.stop).1,(P.infinity P.stop).2]
    exact ⟨arrowPushPower20 f P.stop.property.2.1, arrowPushPower20 f P.stop.property.2.2⟩
  have affine₀ (f : A₀.CoordinateRing →ₐ[R] X) :
      let π := Ideal.Quotient.mk (I.map (algebraMap R X))
      π ((f.comp (P₀.cover.left.f P₀.start)) (traceFrobX W₀)) = π ((f (traceFrobX A₀))^q) ∧
      π ((f.comp (P₀.cover.left.f P₀.start)) (traceFrobY W₀)) = π ((f (traceFrobY A₀))^q) := by
    simp only [AlgHom.comp_apply,(P₀.affine P₀.start).1,(P₀.affine P₀.start).2]
    exact ⟨arrowPushPower20 f P₀.start.property.2.1, arrowPushPower20 f P₀.start.property.2.2⟩
  have infinity₀ (f : pdInfinityRing A₀ →ₐ[R] Y) :
      let π := Ideal.Quotient.mk (I.map (algebraMap R Y))
      π ((f.comp (P₀.cover.right.f P₀.stop)) (traceFrobT W₀)) = π ((f (traceFrobT A₀))^q) ∧
      π ((f.comp (P₀.cover.right.f P₀.stop)) (traceFrobZ W₀)) = π ((f (traceFrobZ A₀))^q) := by
    simp only [AlgHom.comp_apply,(P₀.infinity P₀.stop).1,(P₀.infinity P₀.stop).2]
    exact ⟨arrowPushPower20 f P₀.stop.property.2.1, arrowPushPower20 f P₀.stop.property.2.2⟩
  obtain ⟨H,real,al,wl,ar,wr⟩ := transportPowerKillCover (Z := Z) W g m' hm hp hn q
    (a.left.f i (traceFrobX A)) (a.left.f i (traceFrobY A))
    (a.right.f j (traceFrobT A)) (a.right.f j (traceFrobZ A)) h.1 h.2.1
    _ ((b.left.f v).comp (w.left.f k)) _ ((b.right.f t).comp (w.right.f m))
    (affine _) h.2.2.1 (infinity _) h.2.2.2
  obtain ⟨H₀,real₀,al₀,wl₀,ar₀,wr₀⟩ := transportPowerKillCover (Z := Z) W₀ g m' hm hp hn q
    (a₀.left.f i₀ (traceFrobX A₀)) (a₀.left.f i₀ (traceFrobY A₀))
    (a₀.right.f j₀ (traceFrobT A₀)) (a₀.right.f j₀ (traceFrobZ A₀)) h₀.1 h₀.2.1
    _ ((b.left.f v).comp (w₀.left.f k₀)) _ ((b.right.f t).comp (w₀.right.f m₀))
    (affine₀ _) h₀.2.2.1 (infinity₀ _) h₀.2.2.2
  refine TransportArrowDiagram.mk a w b H i j k m v t ⟨false⟩ ⟨false⟩ ha hw hb real
    ?_ ?_ ?_ ?_ mid last a₀ w₀ H₀ i₀ j₀ k₀ m₀ ⟨false⟩ ⟨false⟩ ha₀ hw₀ real₀
    ?_ ?_ ?_ ?_ idA idW matA matW
  · exact ⟨⟨false⟩, fun x => DFunLike.congr_fun al x⟩
  · exact ⟨⟨false⟩, fun x => DFunLike.congr_fun ar x⟩
  · exact ⟨⟨true⟩, fun x => DFunLike.congr_fun wl x⟩
  · exact ⟨⟨true⟩, fun x => DFunLike.congr_fun wr x⟩
  · exact ⟨⟨false⟩, fun x => DFunLike.congr_fun al₀ x⟩
  · exact ⟨⟨false⟩, fun x => DFunLike.congr_fun ar₀ x⟩
  · exact ⟨⟨true⟩, fun x => DFunLike.congr_fun wl₀ x⟩
  · exact ⟨⟨true⟩, fun x => DFunLike.congr_fun wr₀ x⟩
#print axioms TransportArrowDiagram.ofCoordinates20
end Q484.Crystal

