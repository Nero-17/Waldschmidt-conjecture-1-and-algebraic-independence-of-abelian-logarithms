import Q484.CrystalFull.TransportLiftSquareMatrix
import Q484.CrystalFull.TransportGraphComplete
namespace Q484.Crystal
universe u
set_option maxHeartbeats 5500000
inductive TransportArrowDiagram {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I} {N : ℕ}
    {W A : WeierstrassCurve.Affine R} [W.IsElliptic] [A.IsElliptic] {q : ℕ}
    {A₀ W₀ : WeierstrassCurve.Affine R} [A₀.IsElliptic] [W₀.IsElliptic]
    (P : TraceFrobAction g N A W q) (P₀ : TraceFrobAction g N A₀ W₀ q)
    (D₁ D₂ : Matrix (Fin 2) (Fin 2) R) : Prop where
  | mk
    {X Y Z : Type u} [CommRing X] [CommRing Y] [CommRing Z]
  [Algebra R X] [Algebra R Y] [Algebra R Z]
  [Algebra X Z] [Algebra Y Z] [IsScalarTower R X Z] [IsScalarTower R Y Z]
  {L M J : Type u}

    {U V S : Type u} [CommRing U] [CommRing V] [CommRing S]
    [Algebra R U] [Algebra R V] [Algebra R S] [Algebra U S] [Algebra V S]
    [IsScalarTower R U S] [IsScalarTower R V S]
    {D E F D' E' F' D'' E'' F'' : Type u}
    (a : PrimitiveCover R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) X Y Z D E F)
    (w : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) U V S D' E' F')
    (b : PrimitiveCover R U V S X Y Z D'' E'' F'')
    (H : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) X Y Z L M J)
    (i : D) (j : E) (k : D') (m : E') (v : D'') (t : E'') (r : L) (s : M)
    (ha : a.realized g N) (hw : w.realized g N) (hb : b.realized g N) (hH : H.realized g N)
    (al : ∃ l, ∀ x, H.left.f l x = a.left.f i (P.cover.left.f P.start x))
    (ar : ∃ l, ∀ y, H.right.f l y = a.right.f j (P.cover.right.f P.stop y))
    (wl : ∃ l, ∀ x, H.left.f l x = b.left.f v (w.left.f k x))
    (wr : ∃ l, ∀ y, H.right.f l y = b.right.f t (w.right.f m y))
    (mid : (R × R) ≃ₗ[R] (curveCech R U V S).homology)
    (last : (R × R) ≃ₗ[R] (curveCech R X Y Z).homology)

    {D₀ E₀ F₀ D₁' E₁' F₁' L₀ M₀ J₀ : Type u}
    (a₀ : PrimitiveCover R A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀) X Y Z D₀ E₀ F₀)
    (w₀ : PrimitiveCover R W₀.CoordinateRing (pdInfinityRing W₀) (pdAffineIntersection W₀) U V S D₁' E₁' F₁')
    (H₀ : PrimitiveCover R W₀.CoordinateRing (pdInfinityRing W₀) (pdAffineIntersection W₀) X Y Z L₀ M₀ J₀)
    (i₀ : D₀) (j₀ : E₀) (k₀ : D₁') (m₀ : E₁') (r₀ : L₀) (s₀ : M₀)
    (ha₀ : a₀.realized g N) (hw₀ : w₀.realized g N) (hH₀ : H₀.realized g N)
    (al₀ : ∃ l, ∀ x, H₀.left.f l x = a₀.left.f i₀ (P₀.cover.left.f P₀.start x))
    (ar₀ : ∃ l, ∀ y, H₀.right.f l y = a₀.right.f j₀ (P₀.cover.right.f P₀.stop y))
    (wl₀ : ∃ l, ∀ x, H₀.left.f l x = b.left.f v (w₀.left.f k₀ x))
    (wr₀ : ∃ l, ∀ y, H₀.right.f l y = b.right.f t (w₀.right.f m₀ y))
    (idA : transportLiftMatrix (traceTransportBasis A₀).equiv last (a₀.homologyMap i₀ j₀) = 1)
    (idW : transportLiftMatrix (traceTransportBasis W₀).equiv mid (w₀.homologyMap k₀ m₀) = 1)
    (matA : transportLiftMatrix (traceTransportBasis A).equiv last (a.homologyMap i j) = D₁)
    (matW : transportLiftMatrix (traceTransportBasis W).equiv mid (w.homologyMap k m) = D₂) :
    TransportArrowDiagram P P₀ D₁ D₂

theorem TransportArrowDiagram.square {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I} {N : ℕ}
    {W A : WeierstrassCurve.Affine R} [W.IsElliptic] [A.IsElliptic] {q : ℕ}
    {A₀ W₀ : WeierstrassCurve.Affine R} [A₀.IsElliptic] [W₀.IsElliptic]
    {P : TraceFrobAction g N A W q} {P₀ : TraceFrobAction g N A₀ W₀ q} {D₁ D₂ : Matrix (Fin 2) (Fin 2) R}
    (h : TransportArrowDiagram P P₀ D₁ D₂) : P.matrix * D₁ = D₂ * P₀.matrix := by
  cases h with
  | mk a w b H i j k m v t r s ha hw hb hH al ar wl wr mid last a₀ w₀ H₀ i₀ j₀ k₀ m₀ r₀ s₀ ha₀ hw₀ hH₀ al₀ ar₀ wl₀ wr₀ idA idW matA matW =>
    have eq := (transport_lift_composite P₀.cover a₀ H₀ P₀.start P₀.stop i₀ j₀ r₀ s₀ P₀.real ha₀ hH₀ al₀ ar₀
      (traceTransportBasis A₀).equiv last).trans
      (transport_lift_composite w₀ b H₀ k₀ m₀ v t r₀ s₀ hw₀ hb hH₀ wl₀ wr₀ mid last).symm
    rw [idA,idW,mul_one,one_mul] at eq
    rw [← matA,← matW]
    have lastEq := (transport_lift_composite P.cover a H P.start P.stop i j r s P.real ha hH al ar
      (traceTransportBasis A).equiv last).trans
      (transport_lift_composite w b H k m v t r s hw hb hH wl wr mid last).symm
    rw [← eq] at lastEq
    exact lastEq
#print axioms TransportArrowDiagram.square
end Q484.Crystal
