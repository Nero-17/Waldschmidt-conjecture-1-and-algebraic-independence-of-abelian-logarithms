import Q484.HeightFull.VectorOpenSquare
import Q484.Geometry.TorsorLocal
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {K F : Type} [Field K] [Field F] [Algebra K F] (A : AbelianVariety K)

noncomputable def vectorOpenPoint (U : A.variety.left.Opens) (y : A.pointsOver F)
    (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ U) :
    Over.mk (fieldSpecMap K F) ⟶ vectorOpen A U :=
  liftOpenPoint U y.toMul hy

theorem vectorOpenPoint_fac (U : A.variety.left.Opens) (y : A.pointsOver F)
    (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ U) :
    vectorOpenPoint A U y hy ≫ vectorOpenMap A U = y.toMul :=
  liftOpenPoint_fac U y.toMul hy

theorem vectorOpenPoint_unique (U : A.variety.left.Opens) (y : A.pointsOver F)
    (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ U)
    (x : Over.mk (fieldSpecMap K F) ⟶ vectorOpen A U)
    (hx : x ≫ vectorOpenMap A U = y.toMul) : x = vectorOpenPoint A U y hy := by
  apply Over.OverMorphism.ext
  apply (cancel_mono U.ι).mp
  exact congrArg (fun z => z.left) (hx.trans (vectorOpenPoint_fac A U y hy).symm)

theorem vectorOpenPoint_le {W U : A.variety.left.Opens} (h : W ≤ U)
    (y : A.pointsOver F) (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ W) :
    vectorOpenPoint A W y hy ≫ vectorOpenLE A h = vectorOpenPoint A U y (h hy) := by
  apply vectorOpenPoint_unique
  have hf : vectorOpenLE A h ≫ vectorOpenMap A U = vectorOpenMap A W :=
    Over.OverMorphism.ext (Scheme.homOfLE_ι A.variety.left h)
  rw [Category.assoc,hf,vectorOpenPoint_fac]

theorem vectorOpenPoint_inf (U V : A.variety.left.Opens) (y : A.pointsOver F)
    (hu : y.toMul.left (⊥ : PrimeSpectrum F) ∈ U)
    (hv : y.toMul.left (⊥ : PrimeSpectrum F) ∈ V) :
    vectorOpenPoint A (U ⊓ V) y ⟨hu,hv⟩ ≫ vectorOpenLE A inf_le_left =
      vectorOpenPoint A U y hu ∧
    vectorOpenPoint A (U ⊓ V) y ⟨hu,hv⟩ ≫ vectorOpenLE A inf_le_right =
      vectorOpenPoint A V y hv :=
  ⟨vectorOpenPoint_le A inf_le_left y ⟨hu,hv⟩,vectorOpenPoint_le A inf_le_right y ⟨hu,hv⟩⟩

#print axioms vectorOpenPoint_fac
#print axioms vectorOpenPoint_unique
#print axioms vectorOpenPoint_le
#print axioms vectorOpenPoint_inf
end Q484.HeightFull
