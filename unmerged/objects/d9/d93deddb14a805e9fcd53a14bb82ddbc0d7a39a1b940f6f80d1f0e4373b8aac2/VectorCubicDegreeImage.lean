import Q484.HeightFull.VectorCubicDegreeUpper
import Q484.HeightFull.VectorCubicValue
import Q484.HeightFull.VectorPlaneEquation
import Q484.HeightFull.VectorPlaneCover

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.AddGraph Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Local
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) (univ : E.universal)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
local notation "O" => (e ⁻¹ᵁ U K 1)
local notation "Z" => (e ⁻¹ᵁ U K 2)
attribute [local instance] MvPolynomial.weightedGradedAlgebra
include univ in
theorem vectorCubicDegreeImage (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (a b : K) (image : Set.range e = ↑(vectorCubicSet a b)) : E.degree ≤ 1 := by
  have diag (y : A.pointsOver ℂ) (i : Fin 3)
      (hi : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K i) :
      pivotRatios e i y hi i = 1 := by
    unfold pivotRatios
    rw [ratio_diag,map_one,map_one,map_one]
  have cov : Z ⊔ O = ⊤ := by
    apply top_unique
    apply vectorOpenComplexLE A
    intro y _
    by_cases hz : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ Z
    · exact Or.inl hz
    right
    obtain ⟨p,hp⟩ := normalized_exists (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e)
    obtain ⟨i,hi⟩ := hp.unit
    have hm : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K i :=
      (hp.mem i).mp (hi.trans_ne one_ne_zero)
    have zero := not_ne_iff.mp (mt (vectorPlanePivotMem e y i hm 2).mp hz)
    have hv := vectorCubicValue (A := A) (F := ℂ) e he a b image y i hm
    simp only [vectorCubicForm,map_sub,map_mul,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_C,zero,
      mul_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero,zero_sub,neg_eq_zero,
      pow_eq_zero_iff] at hv
    have hne : i ≠ 0 := by
      rintro rfl
      exact one_ne_zero ((diag y 0 hm).symm.trans hv)
    have hne' : i ≠ 2 := by
      rintro rfl
      exact hz hm
    have eq : i = 1 := by omega
    subst i
    exact hm
  letI : Algebra K Γ((O).toScheme,⊤) := vectorOpenAlgebra (vectorOpen A O)
  let s : Γ((O).toScheme,⊤) := -(O).topIso.inv (hyperplaneEq e 1 0)
  let w : Γ((O).toScheme,⊤) := -(O).topIso.inv (hyperplaneEq e 1 2)
  let h := 1 - algebraMap K Γ((O).toScheme,⊤) a * s * w - algebraMap K Γ((O).toScheme,⊤) b * w^2
  apply vectorCubicDegreeUpper E univ e ((O).ι ''ᵁ ((O).toScheme.basicOpen h)) cov he a b rfl
  apply vectorPlaneEquation e he a b
  intro y hy
  have hv := vectorCubicValue (A := A) (F := ℂ) e he a b image y 1 hy
  simp only [vectorCubicForm,map_sub,map_mul,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_C,diag y 1 hy] at hv
  dsimp only
  linear_combination -hv

#print axioms vectorCubicDegreeImage
end Q484.HeightFull
