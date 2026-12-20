import Q484.CrystalFull.Deuring72ChangeRoot
import Q484.CrystalFull.Deuring72ChangeThree
import Q484.CrystalFull.Deuring72ChangeUnit
import Q484.CrystalFull.Deuring72NeronCoords

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve

/-- A change of variables between two good integral equations descends
over any valuation ring. Neither 2 nor 3 needs to be inverted. -/
theorem deuring72_change_integral {K : Type*} [Field K]
    (B : ValuationSubring K) (V W : WeierstrassCurve B) [V.IsElliptic] [W.IsElliptic]
    (v : VariableChange K)
    (eq : v • V.map B.toSubring.subtype = W.map B.toSubring.subtype) :
    ∃ w : VariableChange B, w.map B.toSubring.subtype = v := by
  obtain ⟨u,hu⟩ := deuring72_change_unit B V W v eq
  have eu : B.toSubring.subtype (u : B) = (v.u : K) :=
    congrArg (fun x : Kˣ => (x : K)) hu
  have um : (v.u : K) ∈ B := eu ▸ (show B.toSubring.subtype (u : B) ∈ B from (u : B).property)
  refine deuring72_neron_integral B V W v eq ⟨u,eu⟩ ?_
  let E := V.map B.toSubring.subtype
  have h₂ : E.b₂ ∈ B := by unfold E; rw [map_b₂]; exact V.b₂.property
  have h₄ : E.b₄ ∈ B := by unfold E; rw [map_b₄]; exact V.b₄.property
  have h₆ : E.b₆ ∈ B := by unfold E; rw [map_b₆]; exact V.b₆.property
  have h₈ : E.b₈ ∈ B := by unfold E; rw [map_b₈]; exact V.b₈.property
  change v • E = W.map B.toSubring.subtype at eq
  refine deuring72_change_root B v.r E.b₂ E.b₄ E.b₆ E.b₈ h₂ h₄ h₆ h₈ ?_ ?_
  · rw [deuring72_change_b8 E v, eq, map_b₈]
    exact B.toSubring.mul_mem (B.toSubring.pow_mem um 8) W.b₈.property
  · rw [deuring72_change_b6 E v, eq, map_b₆]
    exact B.toSubring.mul_mem (B.toSubring.pow_mem um 6) W.b₆.property

#print axioms deuring72_change_integral
end Q484.CrystalFull
