import Q484.HeightFull.ChartCentral

namespace Q484.HeightGrid
open Q484.Height Filter Topology
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

/-- A cleared sigma difference formula includes zero arguments via the
regular numerator X*S^2 with value one at the origin. -/
def SigmaDifferenceOn (S A : K → K) (B : AddSubgroup K) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, S (x+y)*S (x-y) = S x^2*A y - A x*S y^2

theorem sigma_fay (S A : K → K) (B : AddSubgroup K)
    (diff : SigmaDifferenceOn S A B) (odd : ∀ x ∈ B, S (-x) = -S x)
    (u v q t : K) (hx : (u+v)/2 ∈ B) (hy : (u-v)/2 ∈ B) (hq : q ∈ B) (ht : t ∈ B) :
    S u*S v*(S (u+v+q+t)*S (q-t)) + S (u+v+t)*S t*(S (u+q)*S (v+q)) =
      S (u+v+q)*S q*(S (u+t)*S (v+t)) := by
  let x := (u+v)/2
  let y := (u-v)/2
  let z := x+q
  let w := x+t
  have hz : z ∈ B := B.add_mem hx hq
  have hw : w ∈ B := B.add_mem hx ht
  have h (a b c d : K) (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B) :
      S (a+b)*S (a-b)*(S (c+d)*S (c-d)) + S (a+d)*S (a-d)*(S (b+c)*S (b-c)) =
        S (a+c)*S (a-c)*(S (b+d)*S (b-d)) := by
    rw [diff a ha b hb,diff c hc d hd,diff a ha d hd,diff b hb c hc,
      diff a ha c hc,diff b hb d hd]
    ring
  have H := h x y z w hx hy hz hw
  have hv : v ∈ B := by
    rw [show v = x-y by unfold x y; ring]
    exact B.sub_mem hx hy
  rw [show x+y = u by unfold x y; ring,show x-y = v by unfold x y; ring,
    show z+w = u+v+q+t by unfold z w x; ring,show z-w = q-t by unfold z w; ring,
    show x+w = u+v+t by unfold w x; ring,show x-w = -t by unfold w; ring,
    show y+z = u+q by unfold z x y; ring,show y-z = -(v+q) by unfold z x y; ring,
    show x+z = u+v+q by unfold z x; ring,show x-z = -q by unfold z; ring,
    show y+w = u+t by unfold w x y; ring,show y-w = -(v+t) by unfold w x y; ring,
    odd t ht,odd _ (B.add_mem hv hq),odd q hq,odd _ (B.add_mem hv ht)] at H
  linear_combination H

theorem sigma_three (S A ζ : K → K) (B : AddSubgroup K) (hb : (B : Set K) ∈ 𝓝 0)
    (diff : SigmaDifferenceOn S A B) (odd : ∀ x ∈ B, S (-x) = -S x)
    (zero : S 0 = 0) (one : HasDerivAt S 1 0)
    (u v q : K) (hx : (u+v)/2 ∈ B) (hy : (u-v)/2 ∈ B) (hq : q ∈ B)
    (du : HasDerivAt S (ζ u*S u) u) (dv : HasDerivAt S (ζ v*S v) v)
    (dq : HasDerivAt S (ζ q*S q) q) (dc : HasDerivAt S (ζ (u+v)*S (u+v)) (u+v))
    (dr : HasDerivAt S (ζ (u+v+q)*S (u+v+q)) (u+v+q)) :
    S (u+q)*S (v+q)*S (u+v) =
      (ζ u+ζ v+ζ q-ζ (u+v+q))*S u*S v*S q*S (u+v+q) := by
  have plus (a : K) (h : HasDerivAt S (ζ a*S a) a) :
      HasDerivAt (fun t => S (a+t)) (ζ a*S a) 0 := by
    have h' : HasDerivAt S (ζ a*S a) (a+0) := by simpa using h
    simpa [Function.comp_def] using h'.comp (0:K) ((hasDerivAt_id' (0:K)).const_add a)
  have minus : HasDerivAt (fun t => S (q-t)) (-(ζ q*S q)) 0 := by
    have h' : HasDerivAt S (ζ q*S q) (q-0) := by simpa using dq
    simpa [Function.comp_def] using h'.comp (0:K) ((hasDerivAt_id' (0:K)).const_sub q)
  have lhs := (((plus _ dr).mul minus).const_mul (S u*S v)).add
    (((plus _ dc).mul one).mul_const (S (u+q)*S (v+q)))
  have rhs := ((plus _ du).mul (plus _ dv)).const_mul (S (u+v+q)*S q)
  have H := lhs.unique (rhs.congr_of_eventuallyEq (by
    filter_upwards [hb] with t ht
    exact sigma_fay S A B diff odd u v q t hx hy hq ht))
  simp only [add_zero,sub_zero,zero,mul_zero,zero_add,mul_one] at H
  linear_combination H

end
end Q484.HeightGrid
