import Q484.HeightFull.VectorOpenPoint
import Q484.Main.EvalNonzero
import Q484.AddSection.Eval

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.Main
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem vectorOpenBasicEval {K F : Type} [Field K] [Field F] [Algebra K F]
    (A : AbelianVariety K) (O V : A.variety.left.Opens) (h : Γ(O.toScheme,⊤))
    (eV : V = O.ι ''ᵁ (O.toScheme.basicOpen h))
    (y : A.pointsOver F) (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ O) :
    ev (vectorOpenPoint A O y hy) h ≠ 0 ↔ y.toMul.left (⊥ : PrimeSpectrum F) ∈ V := by
  let x := vectorOpenPoint A O y hy
  have hf : x.left ≫ O.ι = y.toMul.left := congrArg (fun m => m.left) (vectorOpenPoint_fac A O y hy)
  have he : ev x h = sectionValue ⊤ h x.left trivial := by
    unfold sectionValue
    erw [Scheme.Hom.appLE_eq_app x.left (U := ⊤)]
    rfl
  change ev x h ≠ 0 ↔ _
  rw [he,eval_nonzero,← hf,eV]
  change x.left (⊥ : PrimeSpectrum F) ∈ O.toScheme.basicOpen h ↔
    x.left (⊥ : PrimeSpectrum F) ∈ O.ι ⁻¹ᵁ (O.ι ''ᵁ O.toScheme.basicOpen h)
  rw [O.ι.preimage_image_eq]

#print axioms vectorOpenBasicEval
end Q484.HeightFull
