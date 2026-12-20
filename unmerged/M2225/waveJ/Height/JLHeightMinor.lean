import JKHeightSegre

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem segreUniqueOfMinors {F I J : Type} [Field F] (w : I × J → F)
    (a : I) (b : J) (h : w (a,b) = 1)
    (minor : ∀ i k j l, w (i,j) * w (k,l) - w (i,l) * w (k,j) = 0) :
    ∃! p : (I → F) × (J → F), p.1 a = 1 ∧ p.2 b = 1 ∧
      ∀ i j, w (i,j) = p.1 i * p.2 j := by
  refine ⟨(fun i => w (i,b), fun j => w (a,j)), ⟨h,h,?_⟩, ?_⟩
  · intro i j
    have eq := sub_eq_zero.mp (minor i a j b)
    rw [h, mul_one] at eq
    exact eq
  · rintro ⟨u,v⟩ ⟨hu,hv,prod⟩
    apply Prod.ext
    · funext i
      exact ((prod i b).trans (by rw [hv, mul_one])).symm
    · funext j
      exact ((prod a j).trans (by rw [hu, one_mul])).symm

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K} {n : ℕ}
    (e : A.variety.left ⟶ space (Fin n) K)
    (z : A.pointsOver (AlgebraicClosure K)) (a b : Fin n)
    (ha : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
    (hb : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)

theorem segreChartFieldMinors :
    ∃ (T : IntermediateField K (AlgebraicClosure K)) (_ : NumberField T)
      (w : Fin n × Fin n → T), w (a,b) = 1 ∧
      (∀ i, T.val (w (i,b)) = pivotRatios e a z ha i) ∧
      (∀ j, T.val (w (a,j)) = pivotRatios e b (-z) hb j) ∧
      (∀ i k j l, w (i,j) * w (k,l) - w (i,l) * w (k,j) = 0) ∧
      (∃! p : (Fin n → T) × (Fin n → T), p.1 a = 1 ∧ p.2 b = 1 ∧
        ∀ i j, w (i,j) = p.1 i * p.2 j) := by
  obtain ⟨T,nf,w,h,col,row,prod⟩ := segreChartField e z a b ha hb
  have minor : ∀ i k j l, w (i,j) * w (k,l) - w (i,l) * w (k,j) = 0 := by
    intro i k j l
    rw [prod i j, prod k l, prod i l, prod k j]
    ring
  exact ⟨T,nf,w,h,col,row,minor,segreUniqueOfMinors w a b h minor⟩

end Q484.AddChange
