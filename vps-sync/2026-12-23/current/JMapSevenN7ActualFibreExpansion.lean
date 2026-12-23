import JMapSevenN7ActualFibreTransport
import JMapSevenN7UniversalFibreCoefficients

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddGraph
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000
set_option maxRecDepth 8192

theorem n7ActualFibreExpansion {K I : Type} [Field K] [Fintype I]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (i j r : I)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] (D : Standard A e ![i,j,r])
    (hz : (1 : Over.mk (fieldSpecMap K K) ⟶ A.variety).left
      (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K j) :
    let B := RingHom.ker (n7_chart_map (algebraMap K (n7_graph_pairs A e i j r L → L))
      (n7_graph_variables (L := L) A e i j r))
    let R := MvPolynomial (I ⊕ (I ⊕ I)) K ⧸ B
    let coords := fun t => Ideal.Quotient.mk B (MvPolynomial.X t)
    let X := fun k => coords (.inl k)
    let Y := fun k => coords (.inr (.inl k))
    let Z := fun k => coords (.inr (.inr k))
    let z : Over.mk (fieldSpecMap K K) ⟶ A.variety := 1
    let y₀ := fun k => ambientEval _ z hz (ratios A e ![i,j,r] 1 k)
    let d := fun k => Y k - algebraMap K R (y₀ k)
    let J := Ideal.span (Set.range d)
    let Q := Ideal.Quotient.mk J
    let Δ := fun p q => X p * Z q - X q * Z p
    y₀ j = 1 ∧ Q (X r) * Q (Z i) = 1 ∧ IsUnit (Q (X r)) ∧ IsUnit (Q (Z i)) ∧
    (∀ k, Q (X r) * Q (Z k) = Q (X k)) ∧
    (∀ k, Q (Z i) * Q (X k) = Q (Z k)) ∧
    (∀ p q, Δ p q ∈ J) ∧
    ∃ P : I → I → I → MvPolynomial (I ⊕ (I ⊕ I)) K,
      (∀ p q, Δ p q = ∑ k, MvPolynomial.aeval coords (P p q k) * d k) ∧
      ∀ (F : Type*) [Field F] [Algebra K F] (φ : R →ₐ[K] F) (p q : I),
        φ (Δ p q) = ∑ k, MvPolynomial.eval (fun t => φ (coords t))
          (MvPolynomial.map (algebraMap K F) (P p q k)) * φ (d k) := by
  intro B R coords X Y Z z y₀ d J Q Δ
  obtain ⟨diag,unit,ux,uz,hleft,hright⟩ := n7ActualFibreTransport A e he i j r L D hz
  exact ⟨diag,unit,ux,uz,hleft,hright,n7_expand_all B X Z d i hright⟩

#print axioms n7ActualFibreExpansion
end Q484.PackSeven
