import Q484.CrystalFull.TransportArrowMergePotential20

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] {J : Type u}
    (E : PrimitiveSystem R (pdAffineIntersection W) S J) (v : R × R)
set_option maxHeartbeats 3000000

/-- The affine endpoint is false and the infinity endpoint is true. -/
noncomputable def torsorMixed21 (a b : Bool × J) : S :=
  let z := ((traceTransportBasis W).vector v).val
  let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
  let offset := fun x : Bool × J => if x.1 then (0 : S) else E.f x.2 z.2
  E.integral a.2 b.2 ω + offset b - offset a

theorem torsorMixedAdd21 (a b c : Bool × J) :
    torsorMixed21 W E v a c = torsorMixed21 W E v a b + torsorMixed21 W E v b c := by
  unfold torsorMixed21
  dsimp only
  rw [E.triangle a.2 b.2 c.2]
  abel

theorem torsorMixedRead21 (i j : J) :
    let z := ((traceTransportBasis W).vector v).val
    let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
    let η := KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) z.1.1;
    -torsorMixed21 W E v (false,i) (false,j) = -E.integral i j η ∧
    -torsorMixed21 W E v (false,i) (true,j) = E.f i z.2 - E.integral i j ω ∧
    -torsorMixed21 W E v (true,i) (false,j) = -(E.f j z.2 - E.integral j i ω) ∧
    -torsorMixed21 W E v (true,i) (true,j) = -E.integral i j ω := by
  intro z ω η
  have hc : η - ω = KaehlerDifferential.D R (pdAffineIntersection W) z.2 :=
    sub_eq_zero.mp ((traceTransportBasis W).vector v).property
  have eq := E.Id i j z.2
  rw [← hc,map_sub] at eq
  have hzero : E.integral i i ω = 0 := by
    exact add_left_cancel ((E.triangle i i i ω).symm.trans (add_zero _).symm)
  have rev := E.triangle i j i ω
  rw [hzero] at rev
  have back : E.integral j i ω = -E.integral i j ω := by
    exact add_left_cancel (rev.symm.trans (add_neg_cancel (E.integral i j ω)).symm)
  change -(E.integral i j ω + E.f j z.2 - E.f i z.2) = -E.integral i j η ∧
    -(E.integral i j ω + 0 - E.f i z.2) = E.f i z.2 - E.integral i j ω ∧
    -(E.integral i j ω + E.f j z.2 - 0) = -(E.f j z.2 - E.integral j i ω) ∧
    -(E.integral i j ω + 0 - 0) = -E.integral i j ω
  rw [sub_eq_iff_eq_add.mp eq,back]
  refine ⟨?_,?_,?_,?_⟩ <;> abel

#print axioms torsorMixedAdd21
#print axioms torsorMixedRead21
end Q484.Crystal


