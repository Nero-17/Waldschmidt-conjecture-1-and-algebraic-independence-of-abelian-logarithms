import Q484.CrystalFull.TransportLiftSquareMatrix
import Q484.CrystalFull.TransportGraphComplete
namespace Q484.Crystal
universe u
set_option maxHeartbeats 5500000
inductive TransportLiftDiagram {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I} {N : ℕ}
    {W A : WeierstrassCurve.Affine R} [W.IsElliptic] [A.IsElliptic] {q : ℕ}
    (P : TraceFrobAction g N A W q)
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
    (a₀ : PrimitiveCover R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) X Y Z D₀ E₀ F₀)
    (w₀ : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) U V S D₁' E₁' F₁')
    (H₀ : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) X Y Z L₀ M₀ J₀)
    (i₀ : D₀) (j₀ : E₀) (k₀ : D₁') (m₀ : E₁') (r₀ : L₀) (s₀ : M₀)
    (ha₀ : a₀.realized g N) (hw₀ : w₀.realized g N) (hH₀ : H₀.realized g N)
    (al₀ : ∃ l, ∀ x, H₀.left.f l x = a₀.left.f i₀ (P.cover.left.f P.start x))
    (ar₀ : ∃ l, ∀ y, H₀.right.f l y = a₀.right.f j₀ (P.cover.right.f P.stop y))
    (wl₀ : ∃ l, ∀ x, H₀.left.f l x = b.left.f v (w₀.left.f k₀ x))
    (wr₀ : ∃ l, ∀ y, H₀.right.f l y = b.right.f t (w₀.right.f m₀ y))
    (idA : transportLiftMatrix (traceTransportBasis A).equiv last (a₀.homologyMap i₀ j₀) = 1)
    (idW : transportLiftMatrix (traceTransportBasis W).equiv mid (w₀.homologyMap k₀ m₀) = 1)
    (matA : transportLiftMatrix (traceTransportBasis A).equiv last (a.homologyMap i j) = D₁)
    (matW : transportLiftMatrix (traceTransportBasis W).equiv mid (w.homologyMap k m) = D₂) :
    TransportLiftDiagram P D₁ D₂

theorem TransportLiftDiagram.square {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I} {N : ℕ}
    {W A : WeierstrassCurve.Affine R} [W.IsElliptic] [A.IsElliptic] {q : ℕ}
    {P : TraceFrobAction g N A W q} {D₁ D₂ : Matrix (Fin 2) (Fin 2) R}
    (h : TransportLiftDiagram P D₁ D₂) : P.matrix * D₁ = D₂ * P.matrix := by
  cases h with
  | mk a w b H i j k m v t r s ha hw hb hH al ar wl wr mid last a₀ w₀ H₀ i₀ j₀ k₀ m₀ r₀ s₀ ha₀ hw₀ hH₀ al₀ ar₀ wl₀ wr₀ idA idW matA matW =>
    have eq := (transport_lift_composite P.cover a₀ H₀ P.start P.stop i₀ j₀ r₀ s₀ P.real ha₀ hH₀ al₀ ar₀
      (traceTransportBasis A).equiv last).trans
      (transport_lift_composite w₀ b H₀ k₀ m₀ v t r₀ s₀ hw₀ hb hH₀ wl₀ wr₀ mid last).symm
    rw [idA,idW,mul_one,one_mul] at eq
    rw [← matA,← matW]
    exact transport_lift_square P a w b H i j k m v t r s ha hw hb hH al ar wl wr mid last eq.symm

theorem transport_lift_finite {R : Type u} [CommRing R] {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]
    {X Y : Matrix (Fin 2) (Fin 2) R}
    (lifts : ∀ n N : ℕ, ∀ P : TraceFrobAction (traceTransportPadicPD p (R ⧸ (Ideal.span {(p:R)})^(n+1))) N
      (A.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))))
      (W.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))) (p^r),
      TransportLiftDiagram P (X.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))))
        (Y.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))))) :
    TransportFiniteGraph p r A W X Y := fun n N P => (lifts n N P).square

#print axioms transport_lift_finite
end Q484.Crystal
