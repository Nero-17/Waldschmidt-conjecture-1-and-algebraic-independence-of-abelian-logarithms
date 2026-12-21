import Q484.CrystalFull.TransportTorsorRealized24

namespace Q484.CrystalFull
open Q484.Crystal
universe u
attribute [local instance] traceTransportOverlapAlgebra trace_transport_overlap_tower

section
variable {R U V S : Type u} [CommRing R] [CommRing U] [CommRing V] [CommRing S]
    [Algebra R U] [Algebra R V] [Algebra R S] [Algebra U S] [Algebra V S]
    [IsScalarTower R U S] [IsScalarTower R V S]
    {I : Ideal R} {g : DividedPowers I} {N : ℕ}
    (W : WeierstrassCurve.Affine R)
    {A B J : Type*}
    (w : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) U V S A B J)

theorem torsorUnique26 (hw : w.realized g N) (a b : J) :
    (Ideal.Quotient.mkₐ R (I.map (algebraMap R S))).comp (w.both.f a) =
    (Ideal.Quotient.mkₐ R (I.map (algebraMap R S))).comp (w.both.f b) := by
  obtain ⟨_,_,K,d,pos,hs,rflK,_,⟨sys⟩⟩ := hw
  subst K
  apply AlgHom.ext
  intro z
  have h := freePathDiagonal sys a a z
  have k := freePathDiagonal sys a b z
  rw [map_sub, AlgHom.commutes] at h k
  exact (Ideal.Quotient.eq.mpr h).trans (Ideal.Quotient.eq.mpr k).symm

theorem torsorUniqueChoices26 (hw : w.realized g N) (i : A) (j : B) :
    (Ideal.Quotient.mkₐ R (I.map (algebraMap R S))).comp (w.both.f (w.l i)) =
    (Ideal.Quotient.mkₐ R (I.map (algebraMap R S))).comp (w.both.f (w.r j)) :=
  torsorUnique26 W w hw (w.l i) (w.r j)

end
#print axioms torsorUnique26
#print axioms torsorUniqueChoices26
end Q484.CrystalFull
