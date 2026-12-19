import Q484.Height.WeierstrassAction

namespace Q484.Signed
open WeierstrassCurve.Affine Q484.Height
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)

variable (W : WeierstrassCurve.Affine ℚ) [DecidableEq Ω]

noncomputable def katoPointAction30 :
    DistribMulAction Γ₀ (Point (W.baseChange Ω)) :=
  weierstrassAction W Ω

theorem katoPoint_map30 (g : Γ₀) (P : Point (W.baseChange Ω)) :
    letI := katoPointAction30 W
    g • P = Point.map (W' := W) g.toAlgHom P := rfl

theorem katoPoint_fixed30 (P : W.Point) (g : Γ₀) :
    letI := katoPointAction30 W
    g • weierstrassBasePoint W Ω P = weierstrassBasePoint W Ω P :=
  weierstrassBasePoint_fixed W Ω P g

#print axioms katoPointAction30
#print axioms katoPoint_map30
#print axioms katoPoint_fixed30
end Q484.Signed
