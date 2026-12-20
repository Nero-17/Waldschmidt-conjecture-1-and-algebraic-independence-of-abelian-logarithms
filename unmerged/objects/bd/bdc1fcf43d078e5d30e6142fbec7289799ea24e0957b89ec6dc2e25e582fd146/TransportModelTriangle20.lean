import Q484.CrystalFull.TransportModelEdge20
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
set_option maxHeartbeats 2200000
theorem pdUniversalTriangle20 {R D : Type u} [CommRing R] [CommRing D] [Algebra R D]

    (C : Type u) [CommRing C] [Algebra R C]

    {J : Ideal D} (e : DividedPowers J) (a b : C →ₐ[R] D)
    {N : ℕ} (pos : 0 < N) (c : C) (ω : Ω[C⁄R])
    (η : Ω[C⁄R]) (hc : η - ω = KaehlerDifferential.D R C c)
    (t : D) (ht : ∀ (U : Type u) [CommRing U] [Algebra R U] (K : Ideal U)
      (d : DividedPowers K) (hs : (N : U) = 0) (F : D →ₐ[R] U), e.IsDPMorphism d F.toRingHom →
      ∀ (L : Type u) (Q : TracePathAtlas R U C K N L) (i j : L),
        F.comp a = Q.f i → F.comp b = Q.f j → F t = Q.f i c - Q.integral d pos hs i j ω) :
    ∀ (U : Type u) [CommRing U] [Algebra R U] (K : Ideal U)
      (d : DividedPowers K) (hs : (N : U) = 0)
      (L : Type u) (Q : TracePathAtlas R U C K N L) (i j k : L)
      (F G H : D →ₐ[R] U), e.IsDPMorphism d F.toRingHom →
      e.IsDPMorphism d G.toRingHom → e.IsDPMorphism d H.toRingHom →
      F.comp a = Q.f i → F.comp b = Q.f j →
      G.comp a = Q.f j → G.comp b = Q.f k →
      H.comp a = Q.f i → H.comp b = Q.f k →
      -Q.integral d pos hs i j η + G t = H t ∧
      F t - Q.integral d pos hs j k ω = H t := by
  intro U _ _ K d hs L Q i j k F G H hf hg hh fi fj gj gk hi hk
  rw [ht U K d hs F hf L Q i j fi fj,ht U K d hs G hg L Q j k gj gk,
    ht U K d hs H hh L Q i k hi hk,Q.integral_triangle d pos hs i j k,LinearMap.add_apply]
  have eq := Q.integral_exact d pos hs i j c
  rw [← hc,map_sub] at eq
  constructor
  · rw [sub_eq_iff_eq_add.mp eq]
    abel
  · abel
#print axioms pdUniversalTriangle20
end Q484.CrystalFull

