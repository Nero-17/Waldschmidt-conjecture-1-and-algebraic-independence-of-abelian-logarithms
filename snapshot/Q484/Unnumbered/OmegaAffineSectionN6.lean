import Q484.Unnumbered.OmegaSectionsN6
import Q484.Curve.StollChart
namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve WeierstrassCurve.Projective
noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true

theorem omegaAffineSectionN6 {K : Type} [Field K] (A : Over (Spec (.of K)))
    [IsIntegral A.left] (U : A.left.Opens) (hu : genericPoint A.left ∈ U)
    (s : Fin 3 → Γ(A.left,U))
    (P : ellipticTriple (descentProjective A.left.functionField))
    (hs : ∀ i, A.left.presheaf.germ U (genericPoint A.left) hu (s i) = P.val i)
    (hz : P.val 2 ≠ 0) :
    ∃ V : A.left.Opens, genericPoint A.left ∈ V ∧
      ∃ h : V ≤ U, ∀ (x : fieldSource K ⟶ A) (hx : pointSupport A x ∈ V),
      let p := fun i => sectionValue U (s i) x.left (h hx)
      p 2 ≠ 0 ∧ (descentCurve K).Equation (p 0 / p 2) (p 1 / p 2) := by
  letI : Nonempty U := ⟨⟨_,hu⟩⟩
  have eq := (descentCurveEquation _ _).mp
    ((equation_of_Z_ne_zero hz).mp P.property.2)
  field_simp at eq
  have ec : (s 1)^2 * s 2 = (s 0)^3 - s 0 * (s 2)^2 := by
    apply A.left.germToFunctionField_injective U
    change A.left.presheaf.germ U (genericPoint A.left) hu _ =
      A.left.presheaf.germ U (genericPoint A.left) hu _
    simp only [map_mul, map_pow, map_sub, hs]
    linear_combination eq
  refine ⟨A.left.basicOpen (s 2), ?_, A.left.basicOpen_le _, ?_⟩
  · rw [A.left.mem_basicOpen _ _ hu, hs]
    exact isUnit_iff_ne_zero.mpr hz
  intro x hx p
  have h := A.left.basicOpen_le (s 2) hx
  have hn := ((A.left.mem_basicOpen (s 2) (pointSupport A x) h).mp hx).map
    (Lie.augmentation A x)
  rw [stoll_augmentation_section] at hn
  have hp : p 2 ≠ 0 := hn.ne_zero
  refine ⟨hp, (descentCurveEquation _ _).mpr ?_⟩
  have he : (p 1)^2 * p 2 = (p 0)^3 - p 0 * (p 2)^2 := by
    simpa only [p, sectionValue, map_mul, map_pow, map_sub] using
      congrArg (fun a => sectionValue U a x.left h) ec
  field_simp
  linear_combination he

#print axioms omegaAffineSectionN6
end
end Q484.Unnumbered
