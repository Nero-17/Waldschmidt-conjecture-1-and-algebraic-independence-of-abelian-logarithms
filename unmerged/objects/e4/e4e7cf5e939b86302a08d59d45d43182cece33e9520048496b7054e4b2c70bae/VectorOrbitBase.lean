import Q484.HeightComplex.VectorOrbitPackage
import Q484.HeightComplex.SchemeGridBase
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
    (p : H ⟶ A.variety) [IsMonHom p]
local notation "Src" => schemePoints G (Over.mk (fieldSpecMap K F))
local notation "Tgt" => schemePoints H (Over.mk (fieldSpecMap K F))

open WeierstrassCurve.Affine
include deg hs hc k in
theorem vectorOrbitBase [LinearOrder I] [DecidableEq F] [Algebra F ℂ] [IsScalarTower K F ℂ]
    {J : I → Type} (D : MarkedProjectionData G H F J)
    (hf : ∀ i, f i ≫ E.projection = D.baseMap i ≫ p)
    (chart : ∀ x : Tgt, x ≠ 0 → (mapFieldPoints p x).toMul.left
      (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2)
    (aff : Tgt →+ Point (D.curve.baseChange F)) (ha : Function.Injective aff)
    (ψ : Point ((D.curve.baseChange F).baseChange ℂ) ≃+ A.pointsOver ℂ)
    (compat : ∀ x, ψ (complexPointEmbedding D.curve F (aff x)) =
      restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) (mapFieldPoints p x))
    (u : ℂ →+ Point ((D.curve.baseChange F).baseChange ℂ))
    (z t : I → ℂ) (ζ : ℂ → ℂ) (expV : (ℂ × ℂ) →+ E.ambientPoints ℂ)
    {N : ℕ} [NeZero N] {q a : Src} (div : N • q = a) (nz : ∀ i, D.base a i ≠ 0)
    (hq : ∀ i, complexPointEmbedding D.curve F (aff (D.base q i)) = u (z i / N)) :
    let ρ := restrictPoints E.total (changeArrow (IsScalarTower.toAlgHom K F ℂ))
    let sectionV := vectorLocalAtZero E e s ∘ ψ
    let inc := vectorPairMap E (algebraMap K ℂ) c
    let lift := gridVectorHom E f ρ
    (∀ a, expV (0,a) = 0 → a = 0) →
    (∀ a b, u a ≠ 0 → expV (a,b + ζ a) = sectionV (u a) + inc b) →
    (∀ i, lift i a = expV (z i,t i)) →
    ∃ b : I → F, (∀ i, algebraMap F ℂ (b i) = t i - ζ (z i)) ∧
      ∀ i, lift i a = sectionV (complexPointEmbedding D.curve F (aff (D.base a i))) +
        inc (algebraMap F ℂ (b i)) := by
  intro ρ sectionV inc lift vertical ch expP
  let P := fun i => mapFieldPoints (f i) a
  have hp (i) : E.project _ (P i) = mapFieldPoints p (D.base a i) := by
    apply Additive.toMul.injective
    change (a.toMul ≫ f i) ≫ E.projection = (a.toMul ≫ D.baseMap i) ≫ p
    rw [Category.assoc,hf,Category.assoc]
  have hy (i) : (E.project _ (P i)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2 := by
    rw [hp]
    exact chart _ (nz i)
  let b := fun i => vectorAt E (P i) (sectionValueAt E e s 2 (E.project _ (P i)) (hy i)) k /
      algebraMap K F (c k)
  have sec (i) : lift i a = sectionV (complexPointEmbedding D.curve F (aff (D.base a i))) +
        inc (algebraMap F ℂ (b i)) := by
    symm
    apply vectorOrbitEmbedding E deg e s hs c hc k D.curve ψ (P i) _ (b i) _ _ ⟨hy i,rfl⟩
    · rw [compat,← hp]
      exact congrArg Additive.ofMul (Category.assoc _ (P i).toMul E.projection)
    · exact (map_ne_zero_iff aff ha).mpr (nz i)
  refine ⟨b,?_,sec⟩
  intro i
  have he := D.gridAffineBase aff u div z hq i
  have hn : u (z i) ≠ 0 := by
    rw [he]
    exact (map_ne_zero_iff _ (complexPointEmbedding_injective D.curve F)).mpr
      ((map_ne_zero_iff aff ha).mpr (nz i))
  have h := ch (z i) (algebraMap F ℂ (b i)) hn
  rw [he,← sec i,expP] at h
  have h' : expV (0,algebraMap F ℂ (b i) + ζ (z i) - t i) = 0 := by
    simpa only [Prod.mk_sub_mk,sub_self] using
      (show expV ((z i,algebraMap F ℂ (b i) + ζ (z i)) - (z i,t i)) = 0 by rw [map_sub,h,sub_self])
  exact eq_sub_of_add_eq (sub_eq_zero.mp (vertical _ h'))

#print axioms vectorOrbitBase
end Q484.HeightFull
