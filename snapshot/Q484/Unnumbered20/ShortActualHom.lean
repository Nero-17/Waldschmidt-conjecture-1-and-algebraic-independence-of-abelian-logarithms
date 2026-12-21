import Q484.Height.BernardiDiscModel
import Q484.JointCrystal.Entry75ShortBaseChange

namespace Q484.Height
open Q484.HeightFull Q484.JointCrystal WeierstrassCurve.Affine
open scoped Classical
noncomputable section

variable (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]
    (hW : W.Δ ≠ 0) (K : Type) [Field K] [CharZero K] [DecidableEq K]
local notation "LongK" => (W.map (Int.castRingHom K))
local notation "SquareK" => (WeierstrassCurve.toAffine (WeierstrassCurve.map (bernardiCurve W) (algebraMap ℚ K)))
local notation "ShortK" => (markedShort (WeierstrassCurve.c₄ LongK / 12) (WeierstrassCurve.c₆ LongK / 216))
set_option maxHeartbeats 2100000

private theorem squareInvariants :
    (SquareK).b₂ = (LongK).b₂ ∧ (SquareK).b₄ = (LongK).b₄ ∧
      (SquareK).b₆ = (LongK).b₆ := by
  simp only [WeierstrassCurve.toAffine, bernardiCurve, WeierstrassCurve.Affine.map,
    WeierstrassCurve.map, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    Int.coe_castRingHom, map_zero, map_div₀, map_intCast, map_ofNat]
  push_cast
  exact ⟨by ring, by ring, by ring⟩

/-- Both models have the same fully reduced cubic. Its two translations
cancel in the abscissa. -/
private def squareEquiv : (LongK).Point ≃+ (SquareK).Point := by
  letI : (LongK).IsElliptic := by
    constructor
    simp only [WeierstrassCurve.Affine.map, WeierstrassCurve.map_Δ,
      Int.coe_castRingHom, isUnit_iff_ne_zero]
    exact_mod_cast hW
  letI : (SquareK).IsElliptic := bernardi_curve_elliptic W hW K
  letI : (ShortK).IsElliptic := entry75ShortElliptic LongK
  have e₂ := (squareInvariants W K).1
  have e₄ := (squareInvariants W K).2.1
  have e₆ := (squareInvariants W K).2.2
  have c₄ : (SquareK).c₄ = (LongK).c₄ := by simp only [WeierstrassCurve.c₄,e₂,e₄]
  have c₆ : (SquareK).c₆ = (LongK).c₆ := by simp only [WeierstrassCurve.c₆,e₂,e₄,e₆]
  exact (gridModelEquiv LongK ShortK rfl rfl rfl
    (by simp only [markedShort]; ring) (by simp only [markedShort]; ring)).trans
    (gridModelEquiv SquareK ShortK rfl rfl rfl
      (by rw [c₄]; simp only [markedShort]; ring)
      (by rw [c₆]; simp only [markedShort]; ring)).symm

variable [Algebra ℚ_[p] K]

def shortActualHom : (W.map (Int.castRingHom ℚ_[p])).Point →+ (SquareK).Point :=
  (squareEquiv W hW K).toAddMonoidHom.comp
    (Point.map (W' := W) (IsScalarTower.toAlgHom ℤ ℚ_[p] K))

theorem shortActualHom_injective : Function.Injective (shortActualHom W p hW K) :=
  (squareEquiv W hW K).injective.comp
    (Point.map_injective (W' := W) (IsScalarTower.toAlgHom ℤ ℚ_[p] K))

theorem shortActualHom_some {x y : ℚ_[p]}
    (h : (W.map (Int.castRingHom ℚ_[p])).Nonsingular x y) :
    ∃ h' : (SquareK).Nonsingular (algebraMap ℚ_[p] K x)
        (algebraMap ℚ_[p] K (y + ((W.a₁ : ℚ_[p])*x + W.a₃)/2)),
      shortActualHom W p hW K (.some x y h) = .some _ _ h' := by
  let X := algebraMap ℚ_[p] K x
  let Y := algebraMap ℚ_[p] K y
  have aux : ∃ h' : (SquareK).Nonsingular (X + (LongK).b₂/12 - (SquareK).b₂/12)
      (Y + ((LongK).a₁*X + (LongK).a₃)/2 -
        ((SquareK).a₁*(X + (LongK).b₂/12 - (SquareK).b₂/12) + (SquareK).a₃)/2),
      shortActualHom W p hW K (.some x y h) = .some _ _ h' := ⟨_,rfl⟩
  have z₁ : (SquareK).a₁ = 0 := map_zero (algebraMap ℚ K)
  have z₃ : (SquareK).a₃ = 0 := map_zero (algebraMap ℚ K)
  simp only [(squareInvariants W K).1,add_sub_cancel_right,z₁,z₃,zero_mul,
    add_zero,zero_div,sub_zero] at aux
  simp only [map_add,map_div₀,map_mul,map_intCast,map_ofNat]
  exact aux

#print axioms shortActualHom_injective
#print axioms shortActualHom_some
end
end Q484.Height
