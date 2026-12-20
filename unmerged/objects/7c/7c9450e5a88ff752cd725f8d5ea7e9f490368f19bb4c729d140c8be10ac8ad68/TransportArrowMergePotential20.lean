import Q484.CrystalFull.TransportArrowMergeGridRead20
namespace Q484.Crystal
open KaehlerDifferential
universe u
set_option maxHeartbeats 2400000
theorem arrowMergePotential20 {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] {J : Type u}
    (E : PrimitiveSystem R (pdAffineIntersection W) S J)
    (v : R × R) (i : J) :
    let z := ((traceTransportBasis W).vector v).val
    let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
    let η := KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) z.1.1
    let L := fun j => E.f j z.2 + E.integral i j ω
    let M := fun j => E.integral i j ω
    (∀ j, D R S (L j) = E.pull j η - E.pull i ω) ∧
    (∀ j, D R S (M j) = E.pull j ω - E.pull i ω) ∧
    (∀ j k, L j - M k = E.f j z.2 - E.integral j k ω) ∧
    (∀ j k, L j - L k = -E.integral j k η) ∧
    (∀ j k, M j - M k = -E.integral j k ω) := by
  intro z ω η L M
  have hc : η - ω = D R (pdAffineIntersection W) z.2 :=
    sub_eq_zero.mp ((traceTransportBasis W).vector v).property
  refine ⟨?_,fun j => E.dI i j ω,?_,?_,?_⟩
  · intro j
    unfold L
    rw [map_add,E.dI,← E.pull_D,← hc,map_sub]
    abel
  · intro j k
    unfold L M
    rw [E.triangle i j k ω]
    abel
  · intro j k
    have eq := E.Id j k z.2
    rw [← hc,map_sub] at eq
    unfold L
    rw [E.triangle i j k ω,sub_eq_iff_eq_add.mp eq]
    abel
  · intro j k
    unfold M
    rw [E.triangle i j k ω]
    abel
#print axioms arrowMergePotential20
end Q484.Crystal
