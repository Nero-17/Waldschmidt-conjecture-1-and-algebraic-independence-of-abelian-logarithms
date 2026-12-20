import Q484.SingleCrystal.ChainRootEquivariantPi
import Q484.SingleCrystal.ChainVectorModel
import Q484.Geometry.Galois
import Q484.AddSection.ChartSection
namespace Q484.JointCrystal
open Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [NumberField K]

theorem chainRootVectorSection (F : Type) [Field F] [NumberField F] [Algebra K F]
    [FiniteDimensional K F] (M : ManyNodeVectorModel K) (R : M.E.points)
    (ord : addOrderOf (M.E.project _ R) = 0) :
    ∃ t : M.A.pointsOver F →+ M.E.ambientPoints F, (∀ x, M.E.project _ (t x) = x) ∧
      (∀ (g : F ≃ₐ[K] F) x, t (g • x) = g • t x) ∧
      t (restrictPoints M.A.variety (fieldPointArrow K F) (M.E.project _ R)) =
        restrictPoints M.E.total (fieldPointArrow K F) R := by
  let T := Over.mk (fieldSpecMap K F)
  have sur : Function.Surjective (M.E.project T) := by
    intro x
    have : IsAffine T.left := by change IsAffine (Spec (.of F)); infer_instance
    obtain ⟨y,hy⟩ := Q484.AddSection.chartSection M.E x.toMul
    exact ⟨Additive.ofMul y,congrArg Additive.ofMul hy⟩
  have equiv (g : F ≃ₐ[K] F) (x : M.E.ambientPoints F) :
      M.E.project T (g • x) = g • M.E.project T x :=
    congrArg Additive.ofMul (Category.assoc (galoisArrow g) x.toMul M.E.projection)
  let κ : (M.E.project T).ker ≃+ (Fin M.E.degree → F) := by
    rw [M.E.project_kernel]
    let e := (Scheme.ΓSpecIso (.of F)).commRingCatIsoToRingEquiv.toAddEquiv
    exact (AddEquiv.ofInjective (M.E.kernel T) (M.E.faithful T)).symm.trans
      (AddEquiv.piCongrRight fun _ => e)
  exact chainRootEquivariantPi (M.E.project T) κ sur equiv _ _
    (fun g => smul_extendPoints g (M.E.project _ R)) (fun g => smul_extendPoints g R)
    ((addOrderOf_injective _ (fieldPoints_injective K F M.A.variety) _).trans ord)
    (congrArg Additive.ofMul (Category.assoc (fieldPointArrow K F) R.toMul M.E.projection))

#print axioms chainRootVectorSection
end Q484.JointCrystal
