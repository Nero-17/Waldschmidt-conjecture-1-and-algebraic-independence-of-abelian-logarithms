import Q484.TenBridge.D11Effective
namespace Q484.Main
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open Q484.Geometry Q484.Spread Module
variable {n m r : ℕ}

def d11Row (M : Matrix (Fin r) (Fin n × Fin m) ℚ) (i : Fin r) :
    (Fin n × Fin m → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ j, M i j * x j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum, mul_left_comm]

def d11Rows (M : Matrix (Fin r) (Fin n × Fin m) ℚ) :
    List ((Fin n × Fin m → ℚ) →ₗ[ℚ] ℚ) :=
  List.ofFn (d11Row M)

def d11ComputeMatrix (M : Matrix (Fin r) (Fin n × Fin m) ℚ) : ℕ :=
  d11Compute (d11Rows M)

theorem d11Rows_spec (M : Matrix (Fin r) (Fin n × Fin m) ℚ)
    (x : Fin n × Fin m → ℚ) :
    (∀ f ∈ d11Rows M, f x = 0) ↔
      ∀ i, (∑ j, M i j * x j) = 0 := by
  constructor
  · intro h i
    exact h (d11Row M i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro h f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact h i

open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
theorem d11_rational_matrix (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : Fin m → A.points) :
    let B := baseChangeAbelian (AlgebraicClosure ℚ) A
    ∃ (F : FamilyGeometry B (geometricTuple A x)) (D : B.parameters (Fin n)),
      B.goodParameters D ∧ rationalBasisChart (AlgebraicClosure ℚ) A b D ∧
      let V := rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D)))
      ∀ (s : ℕ) (M : Matrix (Fin s) (Fin n × Fin m) ℚ),
        (∀ y, y ∈ V ↔ ∀ i, (∑ j, M i j * y j) = 0) →
        ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
          structuralRank ℚ (basisLogMatrix A b p x) = d11ComputeMatrix M ∧
          (basisLogMatrix A b p x).rank = d11ComputeMatrix M := by
  intro B
  obtain ⟨F,D,hD,hb,h⟩ := d11_computation refs flux seed A b x
  refine ⟨F,D,hD,hb,?_⟩
  intro V s M he
  exact h (d11Rows M) (fun y => (he y).trans (d11Rows_spec M y).symm)
#print axioms d11_rational_matrix
end Q484.Main
