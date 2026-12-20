import Q484.SingleCrystal.ChainVectorDouble
namespace Q484.JointCrystal
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency false
open Q484.Height.SigmaPeriods Q484.Height Q484.Crystal WeierstrassCurve.Affine
noncomputable section
variable {K : Type} [Field K] [NumberField K]
namespace ManyNodeVectorModel
variable {F : Type} [Field F] [NumberField F] [Algebra K F]
    {N : ℕ} [NeZero N] (M : ManyNodeVectorModel K)

theorem pure_eq (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (x : M.A.pointsOver F) (Y : M.E.ambientPoints F) (pr : M.E.project _ Y = x)
    (kill : N • Y = 0) : M.pure β x = Y := by
  subst x
  have hx : N • M.E.project _ Y = 0 := by rw [← map_nsmul,kill,map_zero]
  unfold pure
  rw [dif_pos hx]
  let y : killedBy N (M.E.ambientPoints F) := ⟨Y,kill⟩
  exact congrArg Subtype.val ((markedVectorBasis M.E M.e F β).symm_apply_apply y)

theorem value_eq (Y : M.E.ambientPoints F)
    (hy : (M.E.project _ Y).toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2) :
    M.value Y = vectorAt M.E Y (sectionValueAt M.E M.e M.s 2 (M.E.project _ Y) hy) M.k /
      algebraMap K F M.c := by
  simp only [value,dif_pos hy]

variable {I Z : Type} [AddCommGroup Z] (M₀ M₁ : ManyNodeVectorModel K)
    (β₀ : killedBy N (M₀.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (p : Z →+ (I → M₁.E.ambientPoints F))
    (r : ZMod N) (z : Z) (a : Fin 2 → M₀.A.pointsOver F) (b : Fin 2 → M₁.A.pointsOver F)
set_option quotPrecheck false
local notation "v" => (vector M₀ M₁ β₀ β₁ p r z a b)

theorem section_marked (i : I)
    (hy : (M₁.E.project _ (p z i)).toMul.left (⊥ : PrimeSpectrum F) ∈ M₁.e ⁻¹ᵁ U K 2) :
    v (.inl i) = vectorAt M₁.E (p z i)
      (sectionValueAt M₁.E M₁.e M₁.s 2 (M₁.E.project _ (p z i)) hy) M₁.k / algebraMap K F M₁.c :=
  M₁.value_eq (p z i) hy

theorem section_fixed (i : Fin 2) (Y : M₀.E.ambientPoints F)
    (pr : M₀.E.project _ Y = a i) (kill : N • Y = 0)
    (hy : (M₀.E.project _ Y).toMul.left (⊥ : PrimeSpectrum F) ∈ M₀.e ⁻¹ᵁ U K 2) :
    v (.inr (false,i)) = vectorAt M₀.E Y
      (sectionValueAt M₀.E M₀.e M₀.s 2 (M₀.E.project _ Y) hy) M₀.k / algebraMap K F M₀.c := by
  change M₀.value (M₀.pure β₀ (a i)) = _
  rw [M₀.pure_eq β₀ _ Y pr kill]
  exact M₀.value_eq _ hy

theorem section_moving (i : Fin 2) (Y : M₁.E.ambientPoints F)
    (pr : M₁.E.project _ Y = b i) (kill : N • Y = 0)
    (hy : (M₁.E.project _ Y).toMul.left (⊥ : PrimeSpectrum F) ∈ M₁.e ⁻¹ᵁ U K 2) :
    v (.inr (true,i)) = vectorAt M₁.E Y
      (sectionValueAt M₁.E M₁.e M₁.s 2 (M₁.E.project _ Y) hy) M₁.k / algebraMap K F M₁.c := by
  change M₁.value (M₁.pure β₁ (b i)) = _
  rw [M₁.pure_eq β₁ _ Y pr kill]
  exact M₁.value_eq _ hy

#print axioms section_marked
#print axioms section_fixed
#print axioms section_moving
end ManyNodeVectorModel
end
end Q484.JointCrystal
