import Q484.Curve.KummerRank
import Q484.Curve.KummerNatural
import Q484.Curve.PointNorms
import Q484.Curve.PointNormCompatibility
import Q484.Curve.RationalSquare
import Q484.Curve.UnitSupport

namespace Q484.Curve
open Module
noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]

local notation "K" => DescentField
local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve F)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

private def normActualPairSpan {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x y : V) :
    (ZMod 2 × ZMod 2) →ₗ[ZMod 2] V :=
  (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)).smulRight x +
    (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)).smulRight y

private theorem normActualRational (ι : K →+* F) (σ : F →+* F) (hd : finrank ℚ_[2] F = 5)
    (S : Submodule (ZMod 2) (UnitClasses K))
    (h₁ : (unitProjection K (-1)).toAdd ∈ S)
    (h₂ : (unitProjection K (Units.mk0 2 (by norm_num))).toAdd ∈ S) :
    Function.Injective (((normFive (unitClassMap σ)).comp (unitClassMap ι)).comp
      (S.subtype.comp (normActualPairSpan (⟨_,h₁⟩ : S) (⟨_,h₂⟩ : S)))) := by
  let a := (unitProjection F (-1)).toAdd
  let b := (unitProjection F (Units.mk0 2 (by norm_num))).toAdd
  have hn : unitClassMap ι (unitProjection K (-1)).toAdd = a := by
    rw [unitClassMap_mk, show Units.map ι.toMonoidHom (-1) = -1 by
      apply Units.ext
      change ι (-1) = -1
      simp]
  have ht : unitClassMap ι (unitProjection K (Units.mk0 2 (by norm_num))).toAdd = b := by
    rw [unitClassMap_mk, show Units.map ι.toMonoidHom (Units.mk0 2 (by norm_num)) =
      Units.mk0 2 (by norm_num) by
      apply Units.ext
      change ι 2 = 2
      rw [map_ofNat]]
  have sn : unitClassMap σ a = a := by
    unfold a
    rw [unitClassMap_mk, show Units.map σ.toMonoidHom (-1) = -1 by
      apply Units.ext
      change σ (-1) = -1
      simp]
  have st : unitClassMap σ b = b := by
    unfold b
    rw [unitClassMap_mk, show Units.map σ.toMonoidHom (Units.mk0 2 (by norm_num)) =
      Units.mk0 2 (by norm_num) by
      apply Units.ext
      change σ 2 = 2
      rw [map_ofNat]]
  have fixed (w : UnitClasses F) (e : unitClassMap σ w = w) :
      normFive (unitClassMap σ) w = w := by
    have hw : w+w = 0 := by
      have hn := unitClasses_expTwo (Multiplicative.ofAdd w)
      rw [sq] at hn
      exact hn
    simp only [normFive, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, e,
      hw, zero_add]
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  rintro ⟨x,y⟩ h
  have hz := LinearMap.mem_ker.mp h
  change normFive (unitClassMap σ) (unitClassMap ι
    (x • (unitProjection K (-1)).toAdd + y •
      (unitProjection K (Units.mk0 2 (by norm_num))).toAdd)) = 0 at hz
  rw [map_add, map_smul, map_smul, hn, ht, map_add, map_smul, map_smul,
    fixed a sn, fixed b st] at hz
  exact Prod.ext (quinticSquareIndependent F hd x y hz).1
    (quinticSquareIndependent F hd x y hz).2

theorem normKernel_unitSupport_actual (ι : K →+* F) (σ : F →+* F)
    (hd : finrank ℚ_[2] F = 5) :
    finrank (ZMod 2) (LinearMap.ker (((normFive (unitClassMap σ)).comp
      (unitClassMap ι)).comp unitSupport.subtype)) ≤ 2 := by
  let norm := ((normFive (unitClassMap σ)).comp (unitClassMap ι)).comp unitSupport.subtype
  let rational := normActualPairSpan (⟨_, unitSupportNegOne⟩ : unitSupport)
    (⟨_, unitSupportTwo⟩ : unitSupport)
  have inj : Function.Injective (norm.rangeRestrict.comp rational) := by
    intro x y h
    exact normActualRational ι σ hd unitSupport unitSupportNegOne unitSupportTwo
      (congrArg Subtype.val h)
  apply normKernel_bound norm unitSupportBound
  simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective inj

end
end Q484.Curve
