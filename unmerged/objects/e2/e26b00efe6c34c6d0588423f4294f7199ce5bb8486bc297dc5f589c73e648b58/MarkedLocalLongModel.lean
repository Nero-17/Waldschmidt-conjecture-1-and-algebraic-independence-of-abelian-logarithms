import Q484.HeightFull.MarkedCurvePoints
import Q484.Division.IntegralNorm
namespace Q484.HeightFull

variable {L F C V : Type} [Field L] [CharZero L] [Field F] [Algebra L F] [CharZero F]
    [NormedField C] [IsUltrametricDist C]

theorem markedLocalLongModel (M : WeierstrassCurve L)
    (ι : L →+* C) (h₁ : ‖ι M.a₁‖ ≤ 1) (h₂ : ‖ι M.a₂‖ ≤ 1) (h₃ : ‖ι M.a₃‖ ≤ 1)
    (h₄ : ‖ι M.a₄‖ ≤ 1) (h₆ : ‖ι M.a₆‖ ≤ 1)
    (g₂ g₃ : L) (eq₂ : g₂ = M.c₄ / 12) (eq₃ : g₃ = M.c₆ / 216)
    (embed : V → (F →+* C)) (normBase : ∀ v z, ‖embed v (algebraMap L F z)‖ = ‖ι z‖) :
    let W := (markedShort g₂ g₃).baseChange F
    let E := M.baseChange F
    W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0 ∧ W.a₄ = -E.c₄ / 48 ∧ W.a₆ = -E.c₆ / 864 ∧
    (∀ v, ‖embed v E.a₁‖ ≤ 1) ∧ (∀ v, ‖embed v E.a₂‖ ≤ 1) ∧
    (∀ v, ‖embed v E.a₃‖ ≤ 1) ∧ (∀ v, ‖embed v E.a₄‖ ≤ 1) ∧
    (∀ v, ‖embed v E.a₆‖ ≤ 1) := by
  let f := algebraMap L F
  have small (x : L) (hx : ‖ι x‖ ≤ 1) (v : V) : ‖embed v (f x)‖ ≤ 1 :=
    (normBase v x).trans_le hx
  refine ⟨map_zero f, map_zero f, map_zero f, ?_, ?_, small _ h₁, small _ h₂,
    small _ h₃, small _ h₄, small _ h₆⟩
  · change f (-g₂/4) = -(M.map f).c₄/48
    rw [eq₂,WeierstrassCurve.map_c₄,map_div₀,map_neg,map_div₀,map_ofNat,map_ofNat]
    ring
  · change f (-g₃/4) = -(M.map f).c₆/864
    rw [eq₃,WeierstrassCurve.map_c₆,map_div₀,map_neg,map_div₀,map_ofNat,map_ofNat]
    ring

#print axioms markedLocalLongModel
end Q484.HeightFull



