import Q484.ChartPhysical.UniformPresentedRows
import Q484.Readout.SectionPolynomialL
import Q484.OneEquation.MissingLayer
import Q484.ReceivingFull.MixedPresentedFailure
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.OneEquation
open Q484.ChartPhysical Q484.Division Q484.Local
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true

open Q484.ReceivingFull Q484.Main Q484.Mixed
open Q484.CompareFull Q484.QuantTheta
open Q484.Tubes Q484.FourierCut
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
theorem jointChartRows {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (Z : E.total.left.Opens) {ρ : Type} [Fintype ρ] (X : ρ → Γ(E.total.left,Z))
    (present : SourcePresentation E Z X)
    (fw : ∀ {r : ℕ} (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb]
      (i : Fin r) (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i)), characterSection84 E emb i q)
    {dim l : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {base : fieldSource K ⟶ E.total}
    (hx : pointSupport E.total base ∈ Z)
    {power : ℕ} (hp : 2 ≤ power)
    (u : T → ℂ) (target : ℝ)
    {L : Type} [Field L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (k : ℕ) (params : E.parameters (Fin n)) (good : E.goodParameters params)
    (ht : ∀ a, t a = chartDerivative (baseChart ℂ params) a)
    (haff : IsAffineOpen Z) (gen : Function.Surjective (MvPolynomial.aeval (R := K) X)) :
    let C := receivingRegular E Z X hx
    letI := (sectionConstants C).toAlgebra
    ∃ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (P : Fin n → ρ → MvPolynomial ρ K),
      (∀ i j, aeval C.coord (P i j) = D i (C.coord j)) ∧
      SectionDirectionsL (E := E) C params good (fun i => D i) ∧
      (∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
          ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
            sectionValue C.U (D i s) y.toMul.left hy) ∧
      ∃ d : ℕ, ∀ α : {x : ℝ // 0 ≤ x}, ∃ b : ℕ, ∀ m aux, PaperScale m aux →
      ∀ᶠ j in atTop, uniformRowsAt (L := L) E C e exp t bix ιe mark u (fun i => D i)
        target k power d α b (m j) (aux j) := by
  intro C
  letI := (sectionConstants C).toAlgebra
  obtain ⟨D,P,hP,hD,harch⟩ := sectionPolynomialL (E := E) C haff params good
    (receivingRegular_gen E Z X hx gen)
  have ht' : t = baseCoordinates ℂ params good := LinearEquiv.ext ht
  subst t
  refine ⟨D,P,hP,hD,harch,?_⟩
  exact uniformPresentedRows (L := L) E e exp hexp onto ker _ Z X present fw bix ιe mark hx hp
    u target k (fun i => D i) harch

#print axioms jointChartRows
end Q484.OneEquation
