import Q484.CrystalFull.TransportTorsorCommonLift22
import Q484.CrystalFull.TransportFreeDiagonal19

namespace Q484.CrystalFull
open Q484.Crystal
universe u
attribute [local instance] traceTransportOverlapAlgebra trace_transport_overlap_tower

theorem torsorRealized24 {R U V S : Type u} [CommRing R] [CommRing U] [CommRing V] [CommRing S]
    [Algebra R U] [Algebra R V] [Algebra R S] [Algebra U S] [Algebra V S]
    [IsScalarTower R U S] [IsScalarTower R V S]
    {I : Ideal R} {g : DividedPowers I} {N : ℕ}
    (W : WeierstrassCurve.Affine R)
    {A B J : Type*}
    (w : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) U V S A B J)
    (hw : w.realized g N) (i : A) (j : B) :
    let L := (Ideal.Quotient.mkₐ R (I.map (algebraMap R U))).comp (w.left.f i)
    let H := (Ideal.Quotient.mkₐ R (I.map (algebraMap R V))).comp (w.right.f j)
    let x := fun v => torsorResidue22 R I U S (L v)
    let t := fun v => torsorResidue22 R I V S (H v)
    t (traceFrobT W) = x (traceFrobX W) * t (traceFrobZ W) ∧
      x (traceFrobY W) * t (traceFrobZ W) = 1 := by
  intro L H x t
  obtain ⟨_,_,K,d,pos,hs,rflK,_,⟨sys⟩⟩ := hw
  subst K
  let π := Ideal.Quotient.mk (I.map (algebraMap R S))
  let m := π.comp (w.both.f (w.r j)).toRingHom
  have same (z : pdAffineIntersection W) :
      π (w.both.f (w.l i) z) = π (w.both.f (w.r j) z) := by
    have a := freePathDiagonal sys (w.l i) (w.l i) z
    have b := freePathDiagonal sys (w.l i) (w.r j) z
    rw [map_sub,AlgHom.commutes] at a b
    exact (Ideal.Quotient.eq.mpr a).trans (Ideal.Quotient.eq.mpr b).symm
  have l (z : W.CoordinateRing) :
      m (algebraMap W.CoordinateRing (pdAffineIntersection W) z) = x z := by
    change π (w.both.f (w.r j) _) = π (algebraMap U S (w.left.f i z))
    rw [← same, w.lf]
  have r (z : pdInfinityRing W) :
      m (algebraMap (pdInfinityRing W) (pdAffineIntersection W) z) = t z := by
    change π (w.both.f (w.r j) _) = π (algebraMap V S (w.right.f j z))
    rw [w.rf]
  constructor
  · rw [← r, ← l, ← r, ← map_mul]
    exact congrArg m (trace_transport_overlap_coordinates W).1
  · rw [← l, ← r, ← map_mul]
    exact (congrArg m (trace_transport_overlap_coordinates W).2).trans (map_one _)

#print axioms torsorRealized24
end Q484.CrystalFull
