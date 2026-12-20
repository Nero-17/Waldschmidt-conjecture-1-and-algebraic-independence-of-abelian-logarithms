import Q484.CrystalFull.TransportModelFull20
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency true
theorem pdModelGridEdge20 {R : Type u} [CommRing R] {I : Ideal R} (g : DividedPowers I)
    {N : ℕ} (pos : 0 < N) (hN : (N : R) = 0)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] (v : R × R) :
    let z := ((traceTransportBasis W).vector v).val
    let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
    let η := KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) z.1.1
    ∀ (U : Type u) [CommRing U] [Algebra R U] (K : Ideal U)
      (d : DividedPowers K), K = I.map (algebraMap R U) →
      g.IsDPMorphism d (algebraMap R U) →
      ∀ l r : pdAffineIntersection W →ₐ[R] U, (∀ x, l x - r x ∈ K) →
      ∃ c : U, D R U c = freeFormPull l η - freeFormPull r ω ∧
        ∀ (hs : (N : U) = 0) (L : Type u) (Q : TracePathAtlas R U (pdAffineIntersection W) K N L)
          (i j : L), l = Q.f i → r = Q.f j → c = l z.2 - Q.integral d pos hs i j ω := by
  intro z ω η
  obtain ⟨D',hD,hA,J,e,a,b,_,_,env,all⟩ := pdModelFull20 g pos hN W
  letI := hD
  letI := hA
  obtain ⟨t,read,closed,_⟩ := all v
  intro U _ _ K d hK hg l r diff
  obtain ⟨f,⟨hf,fl,fr⟩,_⟩ := env U K d hg l r diff
  refine ⟨f t,?_,?_⟩
  · have h := freeFormPull_baseRel g d e hK hg f hf
      (D R D' t + freeFormPull b ω - freeFormPull a η) closed
    rw [map_sub,map_add,freeFormPull_D,freeFormPull_comp,freeFormPull_comp,fl,fr] at h
    exact eq_sub_iff_add_eq.mpr (sub_eq_zero.mp h)
  · intro hs L Q i j hi hj
    rw [hi]
    exact read U K d hs f hf L Q i j (fl.trans hi) (fr.trans hj)
#print axioms pdModelGridEdge20
end Q484.CrystalFull
