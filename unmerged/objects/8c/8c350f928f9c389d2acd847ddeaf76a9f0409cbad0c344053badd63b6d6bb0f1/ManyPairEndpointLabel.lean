import Q484.JointCrystal.ManyPairReceiveCoords
import Q484.JointCrystal.Entry75ShortGalois
import Q484.CrystalFull.JetLabelLift
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Q484.CrystalFull WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 2100000
variable {L F K G : Type} [Field L] [CharZero L] [Field F] [CharZero F] [DecidableEq F]
  [Algebra L F] [Field K] [CharZero K] [DecidableEq K] [Algebra L K] [AddCommGroup G]
  (W : WeierstrassCurve.Affine L) [W.IsElliptic] (σ : F →ₐ[L] K) {N m : ℕ}
local notation "D" => (markedShort (W.c₄/12) (W.c₆/216))
local notation "B" => (W.baseChange K)
variable (v : killedBy (N*m) (W.baseChange K).Point ≃+ killedBy (N*m) G)

def manyPairEndpointPoint (P : killedBy N ((D).baseChange F).Point) :
    killedBy (N*m) (B).Point :=
  ⟨Point.map (W' := W) σ ((entry75ShortBaseChange W F).symm P.val),by
    change (N*m) • Point.map (W' := W) σ ((entry75ShortBaseChange W F).symm P.val) = 0
    rw [mul_nsmul]
    suffices N • Point.map (W' := W) σ ((entry75ShortBaseChange W F).symm P.val) = 0 by rw [this,smul_zero]
    rw [← map_nsmul,← map_nsmul,show N • P.val = 0 from P.property,map_zero,map_zero]⟩

def manyPairEndpointLabel (P : killedBy N ((D).baseChange F).Point) : G :=
  (v (manyPairEndpointPoint W σ P)).val

theorem manyPairEndpointLabel_spec (P : killedBy N ((D).baseChange F).Point) (hp : P.val ≠ 0) :
    let T := manyPairEndpointLabel W σ v P
    N • T = 0 ∧ T ≠ 0 ∧
    jetLabelPoint v T = Point.map (W' := W) σ ((entry75ShortBaseChange W F).symm P.val) ∧
    ∀ r, affineCoords B (jetLabelPoint v T) r =
      σ (affineCoords (W.baseChange F) ((entry75ShortBaseChange W F).symm P.val) r) := by
  intro T
  have hn : N • manyPairEndpointPoint (m:=m) W σ P = 0 := by
    apply Subtype.ext
    change N • Point.map (W' := W) σ ((entry75ShortBaseChange W F).symm P.val) = 0
    rw [← map_nsmul,← map_nsmul,show N • P.val = 0 from P.property,map_zero,map_zero]
  have ht : N • T = 0 := by
    change (N • v (manyPairEndpointPoint W σ P)).val = 0
    rw [← map_nsmul,hn,map_zero]
    rfl
  have hl : jetLabelPoint v T = Point.map (W' := W) σ ((entry75ShortBaseChange W F).symm P.val) := by
    rw [jetLabelPoint_val v T (by rw [mul_nsmul,ht,smul_zero])]
    exact congrArg Subtype.val (v.symm_apply_apply (manyPairEndpointPoint W σ P))
  refine ⟨ht,?_,hl,?_⟩
  · intro h
    have h0 : v (manyPairEndpointPoint W σ P) = 0 := Subtype.ext h
    have h1 := v.injective (h0.trans (map_zero v).symm)
    have h2 : Point.map (W' := W) σ ((entry75ShortBaseChange W F).symm P.val) = 0 :=
      congrArg Subtype.val h1
    exact hp ((entry75ShortBaseChange W F).symm.injective
      ((Point.map_injective (W' := W) σ (h2.trans (map_zero _).symm)).trans (map_zero _).symm))
  · intro r
    rw [hl]
    generalize (entry75ShortBaseChange W F).symm P.val = Q
    cases Q with
    | zero => exact (map_zero σ).symm
    | some x y h => cases r <;> rfl

#print axioms manyPairEndpointLabel_spec
end
end Q484.JointCrystal


