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
    (p : H ⟶ A.variety) [IsMonHom p]
local notation "Src" => schemePoints G (Over.mk (fieldSpecMap K F))
local notation "Tgt" => schemePoints H (Over.mk (fieldSpecMap K F))

open WeierstrassCurve.Affine Q484.Crystal Q484.Mixed ComplexFactor
include deg hs hc in
theorem vectorOrbitPackage [LinearOrder I] [DecidableEq F] [Algebra F ℂ] [IsScalarTower K F ℂ]
    {n N : ℕ} [NeZero N] (D : MarkedProjectionData G H F (upperMarks (I := I)))
    (hf : ∀ i, f i ≫ E.projection = D.baseMap i ≫ p)
    (hp : Function.Injective (mapFieldPoints p : Tgt →+ A.pointsOver F))
    (chart : ∀ x : Tgt, x ≠ 0 → (mapFieldPoints p x).toMul.left
      (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2)
    (aff : Tgt →+ Point (D.curve.baseChange F))
    (ψ : Point ((D.curve.baseChange F).baseChange ℂ) ≃+ A.pointsOver ℂ)
    (compat : ∀ x, ψ (complexPointEmbedding D.curve F (aff x)) =
      restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) (mapFieldPoints p x))
    (v : ZMod N → Src → (Bool → Fin 2 → Tgt) → (I ⊕ (Bool × Fin 2)) → F)
    (hv : ∀ r z Y, Good (D.base z) D.marks → (∀ a j, Y a j ≠ 0) →
      ∀ i, let x := chartVectorLifts E f p e s N z Y i
        ∃ hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
          v r z Y i = vectorAt E x (sectionValueAt E e s 2 (E.project _ x) hy) k /
            algebraMap K F (c k))
    (q : Src) (basis : killedBy N Src ≃+ TorsionCoords I N)
    (β : killedBy N Tgt ≃+ ZMod N × ZMod N)
    (idx : Col I (PairIndex I) ≃ Fin n) :
    let φ := restrictPoints E.total (changeArrow (IsScalarTower.toAlgHom K F ℂ))
    let sectionV := vectorLocalAtZero E e s ∘ ψ
    let inc := vectorPairMap E (algebraMap K ℂ) c
    let rows := hpOrbitInput q basis β idx.symm
    let pts := fun y => combined (D.base (rows y).2.1) (rows y).2.2
    D.ScaledVectorData v ∧
    ∀ y, Good (pts y) (marks D.marks) → ∀ i,
      sectionV (complexPointEmbedding D.curve F (aff (pts y i))) +
        inc (algebraMap F ℂ (v (rows y).1 (rows y).2.1 (rows y).2.2 i)) =
      combined (fun j => gridVectorHom E f φ j (rows y).2.1)
        (fun a j => gridPureHom E p e s φ N ((rows y).2.2 a j)) i := by
  intro φ sectionV inc rows pts
  refine ⟨scaledVectorData_of_chartLifts E deg e s hs c hc k f p D (NeZero.ne N) v hv,?_⟩
  intro y good i
  obtain ⟨hz,hY⟩ := (combined_good _ _ _).mp good
  unfold sectionV
  rw [Function.comp_apply,compat]
  exact vectorOrbitProject E deg e s hs c hc k (IsScalarTower.toAlgHom K F ℂ) f p D hf hp chart
    N (rows y).2.1 (rows y).2.2 good i _ (hv _ _ _ hz hY i)
#print axioms vectorOrbitPackage
end Q484.HeightFull
