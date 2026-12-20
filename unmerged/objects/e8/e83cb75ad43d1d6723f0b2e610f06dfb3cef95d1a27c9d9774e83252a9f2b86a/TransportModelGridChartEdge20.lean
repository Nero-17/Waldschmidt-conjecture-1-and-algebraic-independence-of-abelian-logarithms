import Q484.CrystalFull.TransportModelGridUnique20
import Q484.CrystalFull.TransportModelGridEndpoints20
import Q484.Crystal.PDTaylor
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
set_option maxHeartbeats 3500000
theorem pdGridFormRestrict20 {R B C S : Type u} [CommRing R] [CommRing B]
    [CommRing C] [CommRing S] [Algebra R B] [Algebra R C] [Algebra R S]
    [Algebra B C] [IsScalarTower R B C] (h : C →ₐ[R] S) (ω : Ω[B⁄R]) :
    freeFormPull h (KaehlerDifferential.map R R B C ω) =
    freeFormPull (h.comp (IsScalarTower.toAlgHom R B C)) ω := by
  refine kahler_add_ext ((freeFormPull h).comp ((KaehlerDifferential.map R R B C).restrictScalars R))
    (freeFormPull (h.comp (IsScalarTower.toAlgHom R B C))) ?_ ω
  intro x y
  change freeFormPull h (KaehlerDifferential.map R R B C (x • D R B y)) = _
  rw [map_smul,KaehlerDifferential.map_D,← algebraMap_smul C x,freeFormPull_pair,freeFormPull_pair]
  rfl

theorem pdGridChartEdge20 {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {I : Ideal R} (g : DividedPowers I) {N : ℕ} (pos : 0 < N) (hN : (N : R) = 0)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] {K : Ideal S} (d : DividedPowers K)
    (hK : K = I.map (algebraMap R S)) (hg : g.IsDPMorphism d (algebraMap R S))
    (l : W.CoordinateRing →ₐ[R] S) (r : pdInfinityRing W →ₐ[R] S)
    (ht : Ideal.Quotient.mk K (r (traceFrobT W)) =
      Ideal.Quotient.mk K (l (traceFrobX W)) * Ideal.Quotient.mk K (r (traceFrobZ W)))
    (hy : Ideal.Quotient.mk K (l (traceFrobY W)) * Ideal.Quotient.mk K (r (traceFrobZ W)) = 1) :
    ∃ a b : pdAffineIntersection W →ₐ[R] S,
      a.comp (IsScalarTower.toAlgHom R W.CoordinateRing (pdAffineIntersection W)) = l ∧
      b.comp (IsScalarTower.toAlgHom R (pdInfinityRing W) (pdAffineIntersection W)) = r ∧
      (∀ x, a x - b x ∈ K) ∧
      ∀ v : R × R, let z := ((traceTransportBasis W).vector v).val
      ∃! c : S, D R S c = freeFormPull l z.1.1 - freeFormPull r z.1.2 ∧
        ∀ (hs : (N : S) = 0) (L : Type u) (Q : TracePathAtlas R S (pdAffineIntersection W) K N L)
          (i j : L), a = Q.f i → b = Q.f j → c = a z.2 - Q.integral d pos hs i j
            (KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2) := by
  have hs : (N : S) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap R S) hN
  have nil (x : S) (hx : x ∈ K) : IsNilpotent x := by
    refine ⟨N,pd_nilpotent d hx (p:=N) (a:=1) ?_ ?_⟩
    · rw [pow_one,hs]
    · rw [pow_one]
      exact Nat.dvd_factorial pos le_rfl
  obtain ⟨a,b,ha,hb,diff⟩ := pdModelGridEndpoints20 W nil l r ht hy
  refine ⟨a,b,ha,hb,diff,?_⟩
  intro v z
  have eq := pdModelGridUnique20 g pos hN W v S K d hK hg a b diff
  simp only [pdGridFormRestrict20,ha,hb] at eq
  exact eq
#print axioms pdGridFormRestrict20
#print axioms pdGridChartEdge20
end Q484.CrystalFull
