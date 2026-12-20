import Q484.CrystalFull.TransportModelGridEdge20
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency true
theorem pdModelGridUnique20 {R : Type u} [CommRing R] {I : Ideal R} (g : DividedPowers I)
    {N : ℕ} (pos : 0 < N) (hN : (N : R) = 0)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] (v : R × R) :
    let z := ((traceTransportBasis W).vector v).val
    let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
    let η := KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) z.1.1
    ∀ (U : Type u) [CommRing U] [Algebra R U] (K : Ideal U)
      (d : DividedPowers K), K = I.map (algebraMap R U) →
      g.IsDPMorphism d (algebraMap R U) →
      ∀ l r : pdAffineIntersection W →ₐ[R] U, (∀ x, l x - r x ∈ K) →
      ∃! c : U, D R U c = freeFormPull l η - freeFormPull r ω ∧
        ∀ (hs : (N : U) = 0) (L : Type u) (Q : TracePathAtlas R U (pdAffineIntersection W) K N L)
          (i j : L), l = Q.f i → r = Q.f j → c = l z.2 - Q.integral d pos hs i j ω := by
  intro z ω η U _ _ K d hK hg l r diff
  obtain ⟨c,dc,read⟩ := pdModelGridEdge20 g pos hN W v U K d hK hg l r diff
  refine ⟨c,⟨dc,read⟩,?_⟩
  rintro c' ⟨_,read'⟩
  have hs : (N : U) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap R U) hN
  let F : ULift.{u} Bool → pdAffineIntersection W →ₐ[R] U := fun b => if b.down then r else l
  have hm (i j : ULift.{u} Bool) (x : pdAffineIntersection W) : F i x - F j x ∈ K := by
    rcases i with ⟨i⟩
    rcases j with ⟨j⟩
    cases i <;> cases j <;> simp only [F,Bool.false_eq_true,↓reduceIte,sub_self]
    · exact K.zero_mem
    · exact diff x
    · simpa only [neg_sub] using K.neg_mem (diff x)
    · exact K.zero_mem
  obtain ⟨Q,hQ⟩ := trace_path_local_atlas W (pdAffineIntersection W) d pos hs F hm
  have hl : l = Q.f ⟨false⟩ := by rw [hQ]; rfl
  have hr : r = Q.f ⟨true⟩ := by rw [hQ]; rfl
  exact (read' hs _ Q ⟨false⟩ ⟨true⟩ hl hr).trans (read hs _ Q ⟨false⟩ ⟨true⟩ hl hr).symm
#print axioms pdModelGridUnique20
end Q484.CrystalFull

