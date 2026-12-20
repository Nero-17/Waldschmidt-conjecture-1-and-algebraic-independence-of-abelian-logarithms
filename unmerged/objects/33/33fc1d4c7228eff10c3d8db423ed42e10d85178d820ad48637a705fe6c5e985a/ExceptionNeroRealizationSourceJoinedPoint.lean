import Q484.Crystal.ExceptionNeroRealizationSourceJoined
import Q484.Crystal.ExceptionNeroRealizationSourcePointDegree

namespace Q484.Crystal.NeroFirstCopy
open Q484.Division Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

theorem sourceJoinedPointUnramified {K L J : Type} [Field K] [NumberField K]
    [Field L] [Algebra K L] [IsGalois K L] [DecidableEq L] [Algebra L ℂ]
    (W : J → WeierstrassCurve.Affine K) (b : ∀ a, CurveBetti (W a) L)
    (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ)
    (good : ∀ a, ∀ m : ℕ, 0 < m → ∀ D : IntermediateField K L, ∀ [NumberField D],
      D = IntermediateField.fixedField
        (markedStabilizer K L m (0 : Point ((W a).baseChange L))) →
        unramifiedOutside K D (S ∪ m.primeFactors))
    (C : Subgroup (L ≃ₐ[K] L))
    (hc : let F := IntermediateField.fixedField C
      ∃ _nf : NumberField F, IsGalois K F ∧ F.fixingSubgroup = C ∧
        unramifiedOutside K F (S ∪ n.primeFactors))
    (D : IntermediateField K L) [NumberField D] [IsGalois K D]
    (he : D = IntermediateField.fixedField (C ⊓ ⨅ a,
      markedStabilizer K L n (0 : Point ((W a).baseChange L)))) :
    unramifiedOutside K D (S ∪ n.primeFactors) := by
  refine sourceJoinedUnramified (fun a : J =>
    markedStabilizer K L n (0 : Point ((W a).baseChange L))) C _ ?_ hc D he
  intro a F
  have hd := sourcePointDegree (b a) n hn
  have : FiniteDimensional K F := hd.1
  have : Normal K F := hd.2.1
  have nf : NumberField F := by
    have : FiniteDimensional ℚ F := Module.Finite.trans K F
    constructor <;> infer_instance
  have hg : IsGalois K F := by constructor <;> infer_instance
  exact ⟨nf, hg, sourcePointClosed (L := L) (W a) n, good a n (Nat.pos_of_ne_zero hn) F rfl⟩

#print axioms sourceJoinedPointUnramified
end Q484.Crystal.NeroFirstCopy
