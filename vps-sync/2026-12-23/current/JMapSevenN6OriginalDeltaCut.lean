import Q484.Projection.Homogenize
import Q484.Projection.Divisor
import Q484.Projection.Veronese
import Q484.Projection.Atlas
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial
namespace Q484.Projection
open ProjectiveChart Veronese
open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

private theorem deltaFlatDense {X : Scheme.{0}} [IrreducibleSpace X]
    (V : X.Opens) (hV : Dense (V : Set X))
    {Y : Scheme.{0}} (f : Y ⟶ X) [Flat f] :
    Dense (f ⁻¹ᵁ V : Set Y) := by
  obtain ⟨a,ha⟩ := hV.nonempty
  have hη : genericPoint X ∈ V := (genericPoint_specializes a).mem_open V.isOpen ha
  intro y
  obtain ⟨z,hz,he⟩ := (Flat.generalizingMap f) (genericPoint_specializes (f y))
  have hmem : z ∈ f ⁻¹ᵁ V := by
    change f z ∈ V
    rw [he]
    exact hη
  exact closure_mono (Set.singleton_subset_iff.mpr hmem :
    ({z} : Set Y) ⊆ (f ⁻¹ᵁ V : Set Y)) hz.mem_closure

/-- Cut the original trace determinant open using its specified chart polynomial.
The extra factor excludes the entire omitted coordinate hyperplane. -/
theorem n6OriginalDeltaCut {K I : Type} [Field K] {g m : ℕ}
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (i : I)
    (v : Option (Fin g) → MvPolynomial I K)
    (T : Matrix (Fin m) (Fin m) (MvPolynomial {j : Option (Fin g) // j ≠ none} K))
    (δ' : Γ(A.variety.left, e ⁻¹ᵁ U K i)) :
    let E := fun P : MvPolynomial {j : Option (Fin g) // j ≠ none} K =>
      e.app (U K i) (chartEquiv K i (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun j : {j : Option (Fin g) // j ≠ none} => specialize K i (v j.val)) P))
    δ' = E T.det → δ' ≠ 0 →
    let p := MvPolynomial.eval₂Hom MvPolynomial.C
      (fun j : {j : Option (Fin g) // j ≠ none} => specialize K i (v j.val)) T.det
    let d := p.totalDegree
    let H := MvPolynomial.X i * chartHomogenize i p d
    let D := A.variety.left.basicOpen δ'
    0 < d+1 ∧ H.IsHomogeneous (d+1) ∧ specialize K i H = p ∧
      e ⁻¹ᵁ Proj.basicOpen (grading I K) H = D ∧
      IsAffineOpen D ∧ Dense (D : Set A.variety.left) ∧
      (∀ {Y : Scheme.{0}} (f : Y ⟶ A.variety.left) [Flat f],
        Dense (f ⁻¹ᵁ D : Set Y)) ∧
      ∃ f : space I K ⟶ space (Coord I) K, IsClosedImmersion (e ≫ f) ∧
        (e ≫ f) ≫ projection (Coord I) K = A.variety.hom ∧
        (∀ k, f ⁻¹ᵁ U K k = Proj.basicOpen (grading I K) (forms H d k)) ∧
        (e ≫ f) ⁻¹ᵁ U K none = D := by
  intro E hδ hn p d H D
  have hg : (chartHomogenize i p d).IsHomogeneous d :=
    chartHomogenize_homogeneous i p le_rfl
  have hh : H.IsHomogeneous (d+1) := by
    rw [Nat.add_comm]
    exact (isHomogeneous_X K i).mul hg
  have hs : specialize K i H = p := by
    unfold H
    rw [map_mul, specialize_self, one_mul, specialize_chartHomogenize]
  have cut : e ⁻¹ᵁ Proj.basicOpen (grading I K) H = D := by
    unfold H D
    rw [basicOpen_specialize K i _ hg, specialize_chartHomogenize,
      Scheme.preimage_basicOpen, hδ]
  obtain ⟨aff,dense⟩ := dense_affine_basicOpen A ((affine_U K i).preimage e) δ' hn
  haveI := abelian_integral A
  obtain ⟨f,hc,hf,_,pre⟩ := reembed_map A e he H hh
  refine ⟨Nat.succ_pos d,hh,hs,cut,aff,dense,?_,f,hc,hf,pre,?_⟩
  · intro Y u hu
    exact deltaFlatDense D dense u
  · rw [Scheme.Hom.comp_preimage,pre,forms]
    exact cut

#print axioms n6OriginalDeltaCut
end Q484.Projection
