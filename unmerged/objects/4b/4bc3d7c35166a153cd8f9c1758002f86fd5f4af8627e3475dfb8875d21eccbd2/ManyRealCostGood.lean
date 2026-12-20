import Q484.JointCrystal.ManyRealCostIntegral
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.Division IntermediateField
open IsLocalRing NumberField
attribute [local instance] weierstrassAction
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [DecidableEq L] [IsGalois K L] [IsAlgClosed L]

theorem many_real_cost_good (E : WeierstrassCurve K) [E.IsElliptic]
    (etale : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
      [HenselianLocalRing O] [IsAlgClosed (ResidueField O)] (W : WeierstrassCurve O)
      [W.IsElliptic] (N : ℕ), 0 < N → IsUnit (N : O) → JetModelEtaleTorsion W N) :
    ∃ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) ∧
      ∀ N : ℕ, 0 < N → ∀ F : IntermediateField K L, ∀ [NumberField F],
      F = IntermediateField.fixedField (markedStabilizer K L N (0 : (E.baseChange L).toAffine.Point)) →
      unramifiedOutside K F (T ∪ N.primeFactors) := by
  classical
  let a : Fin 6 → K := ![E.a₁,E.a₂,E.a₃,E.a₄,E.a₆,E.Δ⁻¹]
  choose S hs h using fun i => many_real_cost_integral (L := L) (a i)
  apply many_real_cost_zero E.toAffine (Finset.univ.biUnion S)
  · intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact hs i p hi
  intro l hl ht N hn H O _ _ _ _ _ _ _ _ base compat unit
  choose t tt using fun i => h i l hl
    (fun hi => ht (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩)) H O base compat
  let W : WeierstrassCurve O := ⟨t 0,t 1,t 2,t 3,t 4⟩
  have hw : W.map (algebraMap O H) = E.baseChange H := by
    change WeierstrassCurve.mk _ _ _ _ _ = WeierstrassCurve.mk _ _ _ _ _
    exact congrArg₅ WeierstrassCurve.mk (tt 0) (tt 1) (tt 2) (tt 3) (tt 4)
  have he : W.Δ * t 5 = 1 := by
    apply IsFractionRing.injective O H
    rw [map_mul,← WeierstrassCurve.map_Δ,hw,tt,map_one]
    change (E.map (algebraMap K H)).Δ * algebraMap K H E.Δ⁻¹ = 1
    rw [WeierstrassCurve.map_Δ,← map_mul,mul_inv_cancel₀ E.isUnit_Δ.ne_zero,map_one]
  letI : W.IsElliptic := ⟨⟨⟨W.Δ,t 5,he,(mul_comm _ _).trans he⟩,rfl⟩⟩
  refine ⟨W,?_,etale O W N hn unit⟩
  rw [← WeierstrassCurve.map_map,hw]
  change ((E.map (algebraMap K H)).map (algebraMap H L)).toAffine = _
  rw [WeierstrassCurve.map_map,← IsScalarTower.algebraMap_eq K H L]
  rfl
end Q484.JointCrystal
