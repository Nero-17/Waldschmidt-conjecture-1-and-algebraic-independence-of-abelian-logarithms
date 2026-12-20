import Q484.JointCrystal.CurveTorusInjection
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Readout Q484.Mixed
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A B : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B]
theorem chainSigmaSectionExceptional (f : A ⟶ B) [IsMonHom f]
    (r : fieldRows B L → fieldRows A L) (hr : ∀ a, mapFieldPoints f (r a) = a)
    (Q : fieldRows B L)
    (ordinary : ∀ (g : L ≃ₐ[K] L) a, a ≠ 0 → a ≠ Q → a ≠ -Q → g • r a = r (g • a))
    (exceptional : ∀ a, a = 0 ∨ a = Q ∨ a = -Q →
      ∃ x, r a = restrictPoints A (fieldPointArrow K L) x) :
    ∀ (g : L ≃ₐ[K] L) a, g • r a = r (g • a) := by
  intro g a
  by_cases he : a = 0 ∨ a = Q ∨ a = -Q
  · obtain ⟨x,hx⟩ := exceptional a he
    have e : g • r a = r a := by
      rw [hx]
      exact smul_extendPoints _ _ 
    have ea : g • a = a := by
      have eq := mapFieldPoints_smul f g (r a)
      rw [e,hr] at eq
      exact eq.symm
    rw [e,ea]
  · exact ordinary g a (fun h => he (.inl h)) (fun h => he (.inr (.inl h))) (fun h => he (.inr (.inr h)))
#print axioms chainSigmaSectionExceptional
end Q484.JointCrystal
