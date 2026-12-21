import JActualHeightDefect
import JResumeHeightActualAxis

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K} {n : ℕ}
    (e : A.variety.left ⟶ space (Fin n) K)

def actualAxisValue (z : A.pointsOver (AlgebraicClosure K)) (t : ℝ) : Prop :=
  ∃ (a : Fin n)
    (ha : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
    (L : IntermediateField K (AlgebraicClosure K)) (_ : NumberField L)
    (x : Fin n → L), x a = 1 ∧ (∀ i, L.val (x i) = pivotRatios e a z ha i) ∧
      affineHeight x = t

theorem actualAxisValue_exists (z : A.pointsOver (AlgebraicClosure K)) :
    ∃ t, actualAxisValue e z t := by
  obtain ⟨a,b,ha,hb,L,nL,w,hw,col,row,fac⟩ := segreChartFieldExists e z
  letI : NumberField L := nL
  exact ⟨affineHeight (fun i => w (i,b)), a,ha,L,nL,(fun i => w (i,b)),hw,col,rfl⟩

theorem actualSilvermanOfUpper
    (closed : IsClosedImmersion e) (proj : e ≫ projection (Fin n) K = A.variety.hom)
    (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C B : ℝ)
    (hd : ∀ z, h (z + z) = 4 * h z)
    (bound : ∀ z t, actualAxisValue e z t → |t - h z| ≤ C)
    (upper : ∀ x y u v r s, actualAxisValue e x u → actualAxisValue e y v →
      actualAxisValue e (x + y) r → actualAxisValue e (x - y) s →
      r + s ≤ 2 * u + 2 * v + B) :
    SilvermanGeometric A ∧ SymmetricHeight A := by
  choose H rep using actualAxisValue_exists e
  have law := actualHeightLaw H h C B hd (fun z => bound z _ (rep z))
    (fun x y => upper x y _ _ _ _ (rep x) (rep y) (rep (x + y)) (rep (x - y)))
  apply resumeActualFromAxis e closed proj h C law
  intro z a ha L nL x hx hr
  exact bound z _ ⟨a,ha,L,nL,x,hx,hr,rfl⟩

end Q484.AddChange
