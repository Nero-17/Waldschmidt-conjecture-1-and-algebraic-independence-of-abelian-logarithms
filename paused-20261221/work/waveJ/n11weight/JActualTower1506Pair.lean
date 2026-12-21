import JActualTower1444AtTwo
import JActualTower1444Norm
namespace Q484.Curve
open Module WeierstrassCurve.Affine
open scoped Classical

set_option maxHeartbeats 1200000 in
theorem tower1506Pair [DecidableEq DescentField] [DecidableEq DescentCompletion] :
    ∃ σ : DescentCompletion →+* DescentCompletion,
      Function.Injective (fun j : Fin 5 => σ^[j.val]
        (algebraMap DescentField DescentCompletion descentTheta)) ∧
      ∀ z : ZMod 2 × ZMod 2,
        let loc := onModTwo (descentPointMap (algebraMap DescentField DescentCompletion))
        normFive (unitClassMap σ) (kummerFirstModTwo DescentCompletion (loc (concretePair z))) = 0 ∧
        normFive (unitClassMap σ) (kummerSecondModTwo DescentCompletion (loc (concretePair z))) = 0 := by
  obtain ⟨σ, hσ, hall⟩ := tower1444AtTwo
  refine ⟨σ, hσ, ?_⟩
  rintro ⟨a, b⟩
  apply hall
  change a • (QuotientAddGroup.mk ellipticFirst : ModTwo (descentCurve DescentField).Point) +
    b • (QuotientAddGroup.mk ellipticSecond : ModTwo (descentCurve DescentField).Point) ∈ _
  apply Submodule.add_mem
  · apply Submodule.smul_mem
    exact Submodule.subset_span (by simp)
  · apply Submodule.smul_mem
    exact Submodule.subset_span (by simp)

#print axioms tower1506Pair
end Q484.Curve
