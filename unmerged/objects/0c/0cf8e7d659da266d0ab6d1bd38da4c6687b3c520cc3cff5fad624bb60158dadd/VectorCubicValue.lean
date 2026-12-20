import Q484.HeightFull.VectorCubicClosed
import Q484.HeightFull.VectorPlaneTriple
import Q484.Projection.VeroneseExt
import Q484.Projection.Divisor
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.AddGraph Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Projection.Veronese MvPolynomial
open scoped CategoryTheory.MonObj
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency true
variable {K F : Type} [Field K] [Field F] [Algebra K F] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) (he : e ≫ projection (Fin 3) K = A.variety.hom)

theorem vectorCubicDegree (a b : K) : (vectorCubicForm a b).IsHomogeneous 3 :=
  ((((isHomogeneous_X_pow (R := K) 1 2).mul (isHomogeneous_X K 2)).sub
    (isHomogeneous_X_pow 0 3)).sub ((isHomogeneous_C_mul_X a 0).mul
      (isHomogeneous_X_pow 2 2))).sub ((isHomogeneous_C (Fin 3) b).mul (isHomogeneous_X_pow 2 3))

include he in
theorem vectorFormValue (y : A.pointsOver F) (i : Fin 3)
    (hi : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i)
    (g : MvPolynomial (Fin 3) K) :
    sectionValue (U K i) (chartEquiv K i (specialize K i g)) (y.toMul.left ≫ e) hi =
      aeval (pivotRatios (A := A) (F := F) e i y hi) g := by
  let t := y.toMul.left ≫ e
  have ht : t ⁻¹ᵁ U K i = ⊤ := by
    apply top_unique
    intro z _
    change t z ∈ U K i
    rw [show z = (⊥ : PrimeSpectrum F) from Subsingleton.elim (α := PrimeSpectrum F) _ _]
    exact hi
  have base : t ≫ projection (Fin 3) K = fieldSpecMap K F := by
    unfold t
    rw [Category.assoc,he]
    exact Over.w y.toMul
  let φ := (Scheme.ΓSpecIso (.of F)).hom.hom.comp
    ((pull t i ht).comp ((chartEquiv K i).toRingHom.comp (specialize K i)))
  have hx (j : Fin 3) : φ (X j) = pivotRatios (A := A) (F := F) e i y hi j := by
    change (Scheme.ΓSpecIso (.of F)).hom (homValue t i ht (X j)) = _
    rw [homValue_X]
    exact (chartEval (X := A.variety) (L := F) e i y.toMul hi j).symm
  have hc (c : K) : φ (C c) = algebraMap K F c := by
    have h := pull_constant t i ht
    rw [base] at h
    have h' := ConcreteCategory.congr_hom h c
    change (Scheme.ΓSpecIso (.of F)).hom (pull t i ht (chartEquiv K i (specialize K i (C c)))) = _
    rw [specialize,eval₂Hom_C]
    exact (congrArg (Scheme.ΓSpecIso (.of F)).hom.hom h').trans
      ((ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K F)))
        ((Scheme.ΓSpecIso (.of K)).inv c)).trans (congrArg (algebraMap K F)
          (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).inv_hom_id c)))
  change φ g = _
  induction g using MvPolynomial.induction_on with
  | C c => rw [hc,aeval_C]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | mul_X a j ha => rw [map_mul,map_mul,ha,hx,aeval_X]

include he in
theorem vectorCubicValue (a b : K) (hr : Set.range e = ↑(vectorCubicSet a b))
    (y : A.pointsOver F) (i : Fin 3)
    (hi : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i) :
    aeval (pivotRatios (A := A) (F := F) e i y hi) (vectorCubicForm a b) = 0 := by
  rw [← vectorFormValue (A := A) (F := F) e he y i hi]
  by_contra hn
  have h := (eval_nonzero (L := F) (y.toMul.left ≫ e) (chartEquiv K i (specialize K i (vectorCubicForm a b))) hi).mp hn
  rw [← basicOpen_specialize K i _ (vectorCubicDegree a b),Proj.basicOpen_mul] at h
  have hm : e (y.toMul.left (⊥ : PrimeSpectrum F)) ∈ (vectorCubicSet a b : Set _) := by
    rw [← hr]
    exact ⟨_,rfl⟩
  exact hm h.2

include he in
theorem vectorCubicEquation (a b : K) (hr : Set.range e = ↑(vectorCubicSet a b))
    (W : WeierstrassCurve.Projective F)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (h₄ : W.a₄ = algebraMap K F a) (h₆ : W.a₆ = algebraMap K F b)
    (y : A.pointsOver F) (i : Fin 3)
    (hi : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i) :
    W.Equation (pivotRatios (A := A) (F := F) e i y hi) := by
  have hv := vectorCubicValue (A := A) (F := F) e he a b hr y i hi
  simp only [vectorCubicForm,map_sub,map_mul,map_pow,aeval_X,aeval_C] at hv
  rw [WeierstrassCurve.Projective.equation_iff,h₁,h₂,h₃,h₄,h₆]
  linear_combination hv

#print axioms vectorCubicEquation
#print axioms vectorCubicValue
end Q484.HeightFull
