import Q484.HeightComplex.VectorOrbitProject
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjectionData
open Q484.Height Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) (deg : E.degree = 1)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (s : ∀ k, standardObject A e k ⟶ E.total)
    (hs : ∀ k, s k ≫ E.projection = standardMap A e k)
    (c : Fin E.degree → K) (hc : c ≠ 0) (k : Fin E.degree) (σ : F →ₐ[K] ℂ)
    {I : Type} [CharZero F] {G H : Over (Spec (.of K))}
    [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H]
    (f : I → (G ⟶ E.total)) [∀ i, IsMonHom (f i)]

local notation "Src" => schemePoints G (Over.mk (fieldSpecMap K F))
local notation "Tgt" => A.pointsOver F

open WeierstrassCurve.Affine Q484.Crystal Q484.Mixed ComplexFactor
theorem vectorOrbitScale [LinearOrder I] [DecidableEq F]
    {N : ℕ} (D : MarkedProjectionData G A.variety F (upperMarks (I := I)))
    (hf : ∀ i, f i ≫ E.projection = D.baseMap i)
    (v : ZMod N → Src → (Bool → Fin 2 → Tgt) → (I ⊕ (Bool × Fin 2)) → F)
    (hv : ∀ r z Y, Good (D.base z) D.marks → (∀ a j, Y a j ≠ 0) →
      ∀ i, let x := chartVectorLifts E f (𝟙 A.variety) e s N z Y i
        ∃ hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
          v r z Y i = vectorAt E x (sectionValueAt E e s 2 (E.project _ x) hy) k /
            algebraMap K F (c k)) :
    let p := AddMonoidHom.pi (fun i => mapFieldPoints (L:=F) (f i))
    (∀ z i, D.base z i = E.project _ (p z i)) ∧
    ∀ r z Y, Good (fun i => E.project _ (p z i)) D.marks → (∀ a j, Y a j ≠ 0) →
      ∀ i, let x := chartVectorLifts E f (𝟙 A.variety) e s N z Y i
        ∃ hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
          v r z Y i = vectorAt E x (sectionValueAt E e s 2 (E.project _ x) hy) k /
            algebraMap K F (c k) := by
  intro p
  have he (z : Src) (i : I) : D.base z i = E.project _ (p z i) := by
    change Additive.ofMul (z.toMul ≫ D.baseMap i) =
      Additive.ofMul ((z.toMul ≫ f i) ≫ E.projection)
    rw [← hf,Category.assoc]
  refine ⟨he,?_⟩
  intro r z Y good hY
  apply hv r z Y _ hY
  rwa [show D.base z = _ from funext (he z)]
#print axioms vectorOrbitScale
end Q484.HeightFull
