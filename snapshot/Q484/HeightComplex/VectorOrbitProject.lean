import Q484.HeightFull.VectorOrbitPoint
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

include deg hs hc in
theorem vectorOrbitProject {J : I → Type} (D : MarkedProjectionData G H F J)
    (hf : ∀ i, f i ≫ E.projection = D.baseMap i ≫ p)
    (hp : Function.Injective (mapFieldPoints p : Tgt →+ A.pointsOver F))
    (chart : ∀ x : Tgt, x ≠ 0 → (mapFieldPoints p x).toMul.left
      (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2)
    (N : ℕ) (z : Src) (Y : Bool → Fin 2 → Tgt)
    (good : Good (combined (D.base z) Y) (marks D.marks))
    (i : I ⊕ (Bool × Fin 2)) (B : F)
    (hv : let x := chartVectorLifts E f p e s N z Y i
      ∃ hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
        B = vectorAt E x (sectionValueAt E e s 2 (E.project _ x) hy) k /
          algebraMap K F (c k)) :
    let φ := restrictPoints E.total (changeArrow σ)
    let y := restrictPoints A.variety (changeArrow σ) (mapFieldPoints p (combined (D.base z) Y i))
    vectorLocalAtZero E e s y + vectorPairMap E (algebraMap K ℂ) c (σ B) =
      combined (fun j => gridVectorHom E f φ j z) (fun a j => gridPureHom E p e s φ N (Y a j)) i := by
  intro φ y
  have he : E.project _ (chartVectorLifts E f p e s N z Y i) =
      mapFieldPoints p (combined (D.base z) Y i) := by
    cases i with
    | inl j =>
      apply Additive.toMul.injective
      change (z.toMul ≫ f j) ≫ E.projection = (z.toMul ≫ D.baseMap j) ≫ p
      rw [Category.assoc,hf,Category.assoc]
    | inr a =>
      exact chartLift_project E e s hs N _ (chart (Y a.1 a.2) (good (.inr a)).1)
  refine vectorOrbitChart E deg e s hs c hc k σ f p N z Y i y B ?_ ?_ hv
  · unfold y
    rw [← he]
    exact congrArg Additive.ofMul (Category.assoc (changeArrow σ)
      (chartVectorLifts E f p e s N z Y i).toMul E.projection)
  · letI : Algebra F ℂ := σ.toRingHom.toAlgebra
    have : Epi (changeArrow σ).left := fieldSpecMap_epi F ℂ
    exact (map_ne_zero_iff _ (restrictPoints_injective A.variety (changeArrow σ))).mpr
      ((map_ne_zero_iff _ hp).mpr (good i).1)

#print axioms vectorOrbitProject
end Q484.HeightFull
