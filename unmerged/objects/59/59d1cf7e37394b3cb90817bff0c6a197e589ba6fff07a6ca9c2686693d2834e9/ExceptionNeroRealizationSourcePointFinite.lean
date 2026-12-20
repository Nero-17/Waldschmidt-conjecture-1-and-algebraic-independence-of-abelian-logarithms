import Q484.Crystal.ExceptionNeroRealizationSourceFinite
import Q484.Crystal.ExceptionNeroRealizationSourcePointDegree

namespace Q484.Crystal.NeroFirstCopy
open Q484.Division Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 1800000

theorem sourcePointFinite {K L J : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [DecidableEq L] [Algebra L ℂ] [Fintype J] {W : J → WeierstrassCurve.Affine K}
    (b : ∀ a, CurveBetti (W a) L) (C : Subgroup (L ≃ₐ[K] L)) [C.Normal]
    (n : ℕ) (hn : n ≠ 0)
    (hc : let F := IntermediateField.fixedField C
      FiniteDimensional K F ∧ Normal K F ∧ F.fixingSubgroup = C ∧ Module.finrank K F ≤ n ^ 1) :
    let G := C ⊓ ⨅ a, markedStabilizer K L n (0 : Point ((W a).baseChange L))
    let F := IntermediateField.fixedField G
    FiniteDimensional K F ∧ Normal K F ∧ F.fixingSubgroup = G ∧
      Module.finrank K F ≤ n ^ (1 + 4 * Fintype.card J) := by
  let H := fun a => markedStabilizer K L n (0 : Point ((W a).baseChange L))
  letI : ∀ a, (H a).Normal := fun a => markedStabilizer_normal (by intro τ; simp)
  apply sourceFiniteKernel H C n 1 hc
  intro a
  obtain ⟨fd, normal, bound⟩ := sourcePointDegree (b a) n hn
  exact ⟨fd, normal, sourcePointClosed (L := L) (W a) n, bound⟩

#print axioms sourcePointFinite
end Q484.Crystal.NeroFirstCopy
