import Q484.Crystal.ExceptionNeroFirstCMShiftLevelRedN7
import Q484.Crystal.ExceptionNeroFirstCMShiftRealPlaceN7
import Q484.Crystal.ExceptionNeroFirstCMShiftRealSpecialN7

open IsLocalRing
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency true

theorem firstCMShiftActualRedN7 {F L K : Type} [Field F] [Field L] [Field K]
    [Algebra F L] [CharZero K] (B : ValuationSubring L) [CharP (ResidueField B) 3]
    (σ : F →+* K) (lift : L →+* K) (hlift : ∀ a, lift (algebraMap F L a) = σ a)
    (w : F) (hw : w ^ 2 = -3)
    (D : WeierstrassCurve.Affine (ResidueField B)) [D.IsElliptic]
    (hD : D = ⟨0,0,0,-1,0⟩) :
    let z := Classical.choose (firstCMPlaceModel B σ lift hlift w hw).2.2
    lift (z : L) = σ ((-w-1)/2) ∧ ∀ n : ℕ,
      letI := (firstCMLevelRed B n).toAlgebra
      let u := algebraMap B (firstCMLevelRing B n) z
      firstCMLevelRed B n u = 1 ∧
      ∃ hu : u^2+u+1=0,
        letI := firstCMMapGood B (algebraMap B (firstCMLevelRing B n)) u hu
        let P := Classical.choose (firstCMShiftReal u hu)
        ∃ (f : D.CoordinateRing →ₐ[ResidueField B] D.CoordinateRing)
          (g : pdInfinityRing D →ₐ[ResidueField B] pdInfinityRing D),
          firstCMShiftIsLift (firstCMCurve u) D (P.left.f ()) (P.right.f ()) f g ∧
          f (traceFrobX D) = traceFrobX D + 1 ∧ f (traceFrobY D) = traceFrobY D ∧
          g (traceFrobT D) = traceFrobT D + traceFrobZ D ∧ g (traceFrobZ D) = traceFrobZ D := by
  intro z
  obtain ⟨hr,he,hz⟩ := firstCMShiftRealPlaceN7 B σ lift hlift w hw
  refine ⟨he,?_⟩
  intro n
  letI := (firstCMLevelRed B n).toAlgebra
  let u := algebraMap B (firstCMLevelRing B n) z
  have hu : u^2+u+1=0 := by
    simpa only [map_pow,map_add,map_one,map_zero] using
      congrArg (algebraMap B (firstCMLevelRing B n)) hz
  refine ⟨(firstCMLevelRed_map B n z).trans hr,hu,?_⟩
  letI := firstCMMapGood B (algebraMap B (firstCMLevelRing B n)) u hu
  exact firstCMShiftRealSpecial u hu D hD

#print axioms firstCMShiftActualRedN7
end Q484.Crystal.NeroFirstCopy
