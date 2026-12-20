import Q484.MixedSlots.ThreeGridTorsionXY
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.MixedSlots Q484.Crystal WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {K L M : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
  (E : WeierstrassCurve.Affine K)

def threeGridTorsionMap (g : L ≃ₐ[K] L) :
    Point (E.baseChange L) →+ Point ((E.baseChange L).baseChange ℂ) where
  toFun P := complexPointEmbedding E L (g • P)
  map_zero' := by simp
  map_add' := by intros; simp [smul_add]

theorem threeGridTorsionInj (g : L ≃ₐ[K] L) :
    Function.Injective (threeGridTorsionMap E g) := by
  intro P Q h
  have he : g • P = g • Q := complexPointEmbedding_injective E L h
  simpa only [inv_smul_smul] using congrArg (fun x => g⁻¹ • x) he

theorem threeGridTorsionEval (P : Point (E.baseChange L)) (a : Bool → M)
    (ha : ∀ b, algebraMap M L (a b) = affineCoords _ P b)
    (g : L ≃ₐ[K] L) (φ : M →+* ℂ)
    (hφ : ∀ x, algebraMap L ℂ (g (algebraMap M L x)) = φ x) :
    let W := (E.baseChange L).baseChange ℂ
    φ (a false + algebraMap K M E.b₂/12) =
      affineCoords W (threeGridTorsionMap E g P) false + W.b₂/12 ∧
    φ (2*a true + algebraMap K M E.a₁*a false + algebraMap K M E.a₃) =
      2*affineCoords W (threeGridTorsionMap E g P) true +
        W.a₁*affineCoords W (threeGridTorsionMap E g P) false + W.a₃ := by
  intro W
  have h (b : Bool) : φ (a b) = affineCoords W (threeGridTorsionMap E g P) b := by
    rw [← hφ,ha]
    cases P with
    | zero =>
      change algebraMap L ℂ (g 0) = affineCoords W (threeGridTorsionMap E g 0) b
      rw [map_zero,map_zero,map_zero]
      rfl
    | some x y h => cases b <;> rfl
  have k (x : K) : φ (algebraMap K M x) = algebraMap L ℂ (algebraMap K L x) := by
    rw [← hφ,← IsScalarTower.algebraMap_apply,g.commutes]
  have hb : W.b₂ = algebraMap L ℂ (algebraMap K L E.b₂) := by
    change ((E.map (algebraMap K L)).map (algebraMap L ℂ)).b₂ = _
    rw [WeierstrassCurve.map_b₂,WeierstrassCurve.map_b₂]
  simp only [map_add,map_mul,map_div₀,map_ofNat,h,k,hb]
  constructor <;> first | trivial | rfl
#print axioms threeGridTorsionInj
#print axioms threeGridTorsionEval
end
end Q484.ChartPhysical

