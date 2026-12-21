import Q484.HeightFull.VectorLocalScaled
import Q484.HeightComplex.VectorOrbitActual
import Q484.HeightFull.ScaledVectorData
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjectionData
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) (deg : E.degree = 1)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (s : ∀ k, standardObject A e k ⟶ E.total)
    (hs : ∀ k, s k ≫ E.projection = standardMap A e k)
    (c : Fin E.degree → K) (hc : c ≠ 0) (k : Fin E.degree) (σ : F →ₐ[K] ℂ)

include deg hs hc in
theorem vectorOrbitPoint (x : E.ambientPoints F) (y : A.pointsOver ℂ) (B : F)
    (hproj : E.project _ (changePoint E σ x) = y) (hne : y ≠ 0)
    (hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2)
    (hB : B = vectorAt E x (sectionValueAt E e s 2 (E.project _ x) hy) k /
      algebraMap K F (c k)) :
    vectorLocalAtZero E e s y + vectorPairMap E (algebraMap K ℂ) c (σ B) =
      changePoint E σ x := by
  obtain ⟨b₀,val,recov⟩ := vectorScaledSection E deg e s hs 2 c hc k
  let V := E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K 2)
  have hm : (E.project _ (changePoint E σ x)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈
      e ⁻¹ᵁ U K 2 := (change_mem σ V x.toMul).mpr hy
  have hval : σ B = ambientEval V (changePoint E σ x).toMul hm b₀ := by
    rw [hB,← (val F x hy).1]
    exact change_eval σ V x.toMul hy hm b₀
  rw [vectorLocalAtZero_ne E e s y hne,← hproj,vectorLocalValue,dif_pos hm,hval]
  exact (recov (changePoint E σ x) hm).symm

variable {I : Type} [CharZero F] {G H : Over (Spec (.of K))}
    [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H]
    (f : I → (G ⟶ E.total)) [∀ i, IsMonHom (f i)]
    (p : H ⟶ A.variety) [IsMonHom p]
local notation "Src" => schemePoints G (Over.mk (fieldSpecMap K F))
local notation "Tgt" => schemePoints H (Over.mk (fieldSpecMap K F))

include deg hs hc in
theorem vectorOrbitChart (N : ℕ) (z : Src) (Y : Bool → Fin 2 → Tgt)
    (i : I ⊕ (Bool × Fin 2)) (y : A.pointsOver ℂ) (B : F)
    (hproj : E.project _ (changePoint E σ (chartVectorLifts E f p e s N z Y i)) = y)
    (hne : y ≠ 0)
    (hv : let x := chartVectorLifts E f p e s N z Y i
      ∃ hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
        B = vectorAt E x (sectionValueAt E e s 2 (E.project _ x) hy) k /
          algebraMap K F (c k)) :
    let φ := restrictPoints E.total (changeArrow σ)
    vectorLocalAtZero E e s y + vectorPairMap E (algebraMap K ℂ) c (σ B) =
      Q484.Height.MarkedProjection.combined (fun j => gridVectorHom E f φ j z)
        (fun a j => gridPureHom E p e s φ N (Y a j)) i := by
  intro φ
  obtain ⟨hy,hB⟩ := hv
  exact (vectorOrbitPoint E deg e s hs c hc k σ _ y B hproj hne hy hB).trans
    (chartVectorLifts_apply E f p e s φ N z Y i)

#print axioms vectorOrbitPoint
#print axioms vectorOrbitChart

open Q484.Height Q484.Height.MarkedProjection

include deg hs hc in
theorem scaledVectorData_of_chartLifts {R : Type} {J : I → Type}
    (D : MarkedProjectionData G H F J) {N : ℕ} (hN : N ≠ 0)
    (v : R → Src → (Bool → Fin 2 → Tgt) → (I ⊕ (Bool × Fin 2)) → F)
    (hv : ∀ r z Y, Good (D.base z) D.marks → (∀ a j, Y a j ≠ 0) →
      ∀ i, let x := chartVectorLifts E f p e s N z Y i
        ∃ hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
          v r z Y i = vectorAt E x (sectionValueAt E e s 2 (E.project _ x) hy) k /
            algebraMap K F (c k)) : D.ScaledVectorData v := by
  have ck : c k ≠ 0 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hc
    rw [show k = j by apply Fin.ext; omega]
    exact hj
  have ne := (map_ne_zero_iff (algebraMap K F) (algebraMap K F).injective).mpr ck
  refine ⟨c k,ck,fun r z Y i => v r z Y i * algebraMap K F (c k),?_,?_⟩
  · apply vectorData_of_chartLifts E f p e s D hN hs k
    intro r z Y hz hY i
    obtain ⟨hy,he⟩ := hv r z Y hz hY i
    exact ⟨hy,by rw [he,div_mul_cancel₀ _ ne]⟩
  · intro r z Y _ _ i
    exact (mul_div_cancel_right₀ _ ne).symm

#print axioms scaledVectorData_of_chartLifts

open WeierstrassCurve.Affine
include deg hs hc in
theorem vectorOrbitEmbedding [DecidableEq F] [Algebra F ℂ] [IsScalarTower K F ℂ]
    (W : WeierstrassCurve.Affine K)
    (ψ : Point ((W.baseChange F).baseChange ℂ) ≃+ A.pointsOver ℂ)
    (x : E.ambientPoints F) (P : Point (W.baseChange F)) (B : F)
    (hp : E.project _ (changePoint E (IsScalarTower.toAlgHom K F ℂ) x) =
      ψ (complexPointEmbedding W F P)) (hn : P ≠ 0)
    (hv : ∃ hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
      B = vectorAt E x (sectionValueAt E e s 2 (E.project _ x) hy) k /
        algebraMap K F (c k)) :
    (vectorLocalAtZero E e s ∘ ψ) (complexPointEmbedding W F P) +
      vectorPairMap E (algebraMap K ℂ) c (algebraMap F ℂ B) =
      changePoint E (IsScalarTower.toAlgHom K F ℂ) x := by
  obtain ⟨hy,hB⟩ := hv
  exact vectorOrbitPoint E deg e s hs c hc k (IsScalarTower.toAlgHom K F ℂ)
    x _ B hp ((map_ne_zero_iff ψ ψ.injective).mpr
      ((map_ne_zero_iff _ (complexPointEmbedding_injective W F)).mpr hn)) hy hB

#print axioms vectorOrbitEmbedding
end Q484.HeightFull
