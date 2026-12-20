import Q484.CrystalFull.TransportModelFull20
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
theorem pdModelReal20 {R : Type u} [CommRing R] {I : Ideal R} (g : DividedPowers I)
    {N : ℕ} (pos : 0 < N) (hN : (N : R) = 0)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra R D)
      (J : Ideal D) (e : DividedPowers J) (a b : pdAffineIntersection W →ₐ[R] D),
      g.IsDPMorphism e (algebraMap R D) ∧ (∀ z, a z - b z ∈ J) ∧
      (∀ (S : Type u) [CommRing S] [Algebra R S] (M : Ideal S) (h : DividedPowers M),
        g.IsDPMorphism h (algebraMap R S) → ∀ l q : pdAffineIntersection W →ₐ[R] S,
        (∀ x, l x - q x ∈ M) →
          ∃! f : D →ₐ[R] S, e.IsDPMorphism h f.toRingHom ∧ f.comp a = l ∧ f.comp b = q) ∧
      ∀ v : R × R, ∃ t : D,
      (let z := ((traceTransportBasis W).vector v).val
       pdEdgeRead20 e a b pos z.2
         (KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2) t) ∧
      (let z := ((traceTransportBasis W).vector v).val
       let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
       let η := KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) z.1.1
       KaehlerDifferential.D R D t + freeFormPull b ω - freeFormPull a η ∈ freePDRelations R e) ∧
      ∀ (A : WeierstrassCurve.Affine R) (q : ℕ) (P : TraceFrobAction g N A W q),
      let z := ((traceTransportBasis W).vector v).val
      ∃ (K : Ideal (pdAffineIntersection A)) (d : DividedPowers K),
        K = I.map (algebraMap R (pdAffineIntersection A)) ∧
        g.IsDPMorphism d (algebraMap R (pdAffineIntersection A)) ∧
        ∃! y : D →ₐ[R] pdAffineIntersection A,
          e.IsDPMorphism d y.toRingHom ∧ y.comp a = P.cover.both.f (P.cover.l P.start) ∧
          y.comp b = P.cover.both.f (P.cover.r P.stop) ∧
          y t = (P.cover.oneMap P.start P.stop z).2 := by
  obtain ⟨D,hD,hA,J,e,a,b,base,ab,env,all⟩ := pdModelFull20 g pos hN W
  refine ⟨D,hD,hA,J,e,a,b,base,ab,env,?_⟩
  intro v
  obtain ⟨t,read,hc,ht⟩ := all v
  refine ⟨t,read,hc,?_⟩
  intro A q P z
  obtain ⟨_,_,K,d,_,hs,hK,hd,⟨H⟩⟩ := P.real
  exact ⟨K,d,hK,hd,ht A q P K d hs H hd (P.cover.r P.stop)⟩
#print axioms pdModelReal20
end Q484.CrystalFull

