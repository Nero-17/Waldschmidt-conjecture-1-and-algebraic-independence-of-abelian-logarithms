import Q484.Spectral.ATGTriangle25
namespace Q484.Spectral

def milneSharedTriangle : Prop :=
  ∀ U ∈ n6CompleteTargets, PositivePlacementData U → geodesics25 U →
    ∀ u v a : U.Y, ∃ x y z r : ℝ,
      U.dist u a ^ 2 = x^2+y^2 ∧ U.dist v a ^ 2 = z^2+r^2 ∧
      U.dist u v ^ 2 = (x-z)^2+(y-r)^2 ∧
      ∀ f, geodesic25 U u v f → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        U.dist (f t) a ^ 2 ≤ ((1-t)*x+t*z)^2+((1-t)*y+t*r)^2

theorem milneSharedTriangleIff : milneSharedTriangle ↔ atg34Comparison25 := by
  constructor
  · intro h U hu data geo u v f hf t ht a
    obtain ⟨x,y,z,r,ha,hb,hc,hd⟩ := h U hu data geo u v a
    exact ⟨x,y,z,r,ha,hb,hc,hd f hf t ht⟩
  · intro h U hu data geo u v a
    obtain ⟨f₀,hf₀⟩ := geo u v
    obtain ⟨x,y,z,r,ha,hb,hc,_⟩ := h U hu data geo u v f₀ hf₀ 0 ⟨le_rfl,zero_le_one⟩ a
    refine ⟨x,y,z,r,ha,hb,hc,?_⟩
    intro f hf t ht
    have hid (x y z r : ℝ) :
        ((1-t)*x+t*z)^2+((1-t)*y+t*r)^2 =
          (1-t)*(x^2+y^2)+t*(z^2+r^2)-t*(1-t)*((x-z)^2+(y-r)^2) := by ring
    obtain ⟨x',y',z',r',ha',hb',hc',hd⟩ := h U hu data geo u v f hf t ht a
    rw [hid,← ha',← hb',← hc'] at hd
    rw [hid,← ha,← hb,← hc]
    exact hd

end Q484.Spectral
