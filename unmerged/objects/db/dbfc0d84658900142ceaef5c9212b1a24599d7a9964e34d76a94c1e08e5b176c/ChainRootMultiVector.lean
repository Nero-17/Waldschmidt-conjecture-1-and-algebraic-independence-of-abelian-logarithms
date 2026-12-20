import Q484.SingleCrystal.ChainRootMultiSection
import Q484.SingleCrystal.ChainRootVectorSection
import Q484.SingleCrystal.ChainRootActualMarksOrder
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height.ComplexFactor Q484.AddSection Q484.HeightFull
open scoped Classical CategoryTheory.MonObj
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {K I E : Type} [Field K] [NumberField K] [AddCommGroup E]
    (F : Type) [Field F] [NumberField F] [Algebra K F] [FiniteDimensional K F]
    [DistribMulAction (F ≃ₐ[K] F) E] (M : ManyNodeVectorModel K) (R : I → M.E.points)
theorem chainRootMultiVector
    (ord : ∀ i, addOrderOf (M.E.project _ (R i)) = 0)
    (π : I → E →+ M.A.pointsOver F)
    (eqv : ∀ (g : F ≃ₐ[K] F) z i, π i (g • z) = g • π i z)
    (P₀ : E) (initial : ∀ i, π i P₀ = restrictPoints M.A.variety (fieldPointArrow K F) (M.E.project _ (R i))) :
    ∃ p : E →+ (I → M.E.ambientPoints F), (∀ (g : F ≃ₐ[K] F) z i, p (g • z) i = g • p z i) ∧
      (∀ i a, π i a = M.E.project _ (p a i)) ∧
      ∀ i, p P₀ i = restrictPoints M.E.total (fieldPointArrow K F) (R i) := by
  refine chainRootMultiSection (M.E.project _) π eqv P₀
    (fun i => restrictPoints M.E.total (fieldPointArrow K F) (R i)) ?_
  intro i
  rw [initial]
  exact chainRootVectorSection F M (R i) (ord i)
theorem chainRootMultiVectorMarks [LinearOrder I] {H : Type} [AddCommGroup H]
    (m : ∀ i, upperMarks i → ℤ) (mark : ∀ i, upperMarks i → M.A.points)
    (hm : ∀ i j, mark i j = m i j • M.E.project _ (R j.val))
    (read : M.A.points →+ H) (ind : ∀ i, LinearIndependent ℤ (fun j => read (mark i j)))
    (π : I → E →+ M.A.pointsOver F)
    (eqv : ∀ (g : F ≃ₐ[K] F) z i, π i (g • z) = g • π i z)
    (P₀ : E) (initial : ∀ i, π i P₀ = restrictPoints M.A.variety (fieldPointArrow K F) (M.E.project _ (R i))) :
    ∃ p : E →+ (I → M.E.ambientPoints F), (∀ (g : F ≃ₐ[K] F) z i, p (g • z) i = g • p z i) ∧
      (∀ i a, π i a = M.E.project _ (p a i)) ∧
      ∀ i, p P₀ i = restrictPoints M.E.total (fieldPointArrow K F) (R i) :=
  chainRootMultiVector F M R (M.chainRootActualGroundOrder R m mark hm read ind) π eqv P₀ initial
#print axioms chainRootMultiVector
#print axioms chainRootMultiVectorMarks
end Q484.JointCrystal
