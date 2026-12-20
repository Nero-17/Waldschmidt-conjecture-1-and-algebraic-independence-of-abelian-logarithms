import Q484.Crystal.TraceTransportCanonical

namespace Q484.Crystal.GoodModel25
universe u
variable {R : Type u} [CommRing R] {D : Ideal R} {g : DividedPowers D} {N : ℕ}
    {A B C E : WeierstrassCurve.Affine R}
    [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] [E.IsElliptic]

noncomputable section
abbrev LiftCover (A B : WeierstrassCurve.Affine R) (L M J : Type*) :=
  PrimitiveCover R B.CoordinateRing (pdInfinityRing B) (pdAffineIntersection B)
    A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) L M J

set_option maxHeartbeats 7000000 in
theorem liftSquare {L M J U V W X Y Z : Type*}
    (P : TraceFrobAction g N A B 1) (Q : TraceFrobAction g N C E 1)
    (f : LiftCover A C L M J) (h : LiftCover B E U V W) (d : LiftCover A E X Y Z)
    (i : L) (j : M) (k : U) (m : V) (a b : X) (c e : Y)
    (hf : f.realized g N) (hh : h.realized g N) (hd : d.realized g N)
    (l₁ : ∀ x, d.left.f a x = f.left.f i (Q.cover.left.f Q.start x))
    (r₁ : ∀ x, d.right.f c x = f.right.f j (Q.cover.right.f Q.stop x))
    (l₂ : ∀ x, d.left.f b x = P.cover.left.f P.start (h.left.f k x))
    (r₂ : ∀ x, d.right.f e x = P.cover.right.f P.stop (h.right.f m x)) :
    (f.homologyMap i j).comp (Q.cover.homologyMap Q.start Q.stop) =
      (P.cover.homologyMap P.start P.stop).comp (h.homologyMap k m) := by
  letI := traceTransportOverlapAlgebra E
  letI := trace_transport_overlap_tower E
  letI := trace_transport_overlap_localization E
  have first := trace_transport_realized_compose Q.cover f d Q.start Q.stop i j a c
    Q.real hf hd l₁ r₁ E (traceFrobY E) (traceFrobZ E)
  have second := trace_transport_realized_compose h P.cover d k m P.start P.stop b e
    hh P.real hd l₂ r₂ E (traceFrobY E) (traceFrobZ E)
  exact first.symm.trans ((d.homology_independent b e a c).trans second)

end
end Q484.Crystal.GoodModel25
