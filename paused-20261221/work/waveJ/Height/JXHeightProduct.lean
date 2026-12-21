import JUHeightProduct
import JMHeightClosed
namespace Q484.Height.SegreChart
open MvPolynomial CategoryTheory AlgebraicGeometry
open scoped TensorProduct
variable {I J : Type} (K : Type) [Field K] (a : I) (b : J) [DecidableEq I] [DecidableEq J]
noncomputable def pivotRatio {U : Type} [DecidableEq U] (u v : U) :
    MvPolynomial {w : U // w ≠ u} K := if h : v = u then 1 else X ⟨v,h⟩
noncomputable def tensorRatio (i : I) (j : J) := pivotRatio K a i ⊗ₜ[K] pivotRatio K b j
theorem tensorChart_unique (f : MvPolynomial {ij : I × J // ij ≠ (a,b)} K →ₐ[K]
    (MvPolynomial {i : I // i ≠ a} K ⊗[K] MvPolynomial {j : J // j ≠ b} K))
    (h : ∀ ij : {ij : I × J // ij ≠ (a,b)}, f (X ij) = tensorRatio K a b ij.val.1 ij.val.2) :
    f = tensorChartMap K a b ∧ IsClosedImmersion (Spec.map (CommRingCat.ofHom f.toRingHom)) ∧
    (∀ i : {i : I // i ≠ a}, f (X ⟨(i.val,b), fun e => i.property (congrArg Prod.fst e)⟩) =
      X i ⊗ₜ[K] 1) ∧
    (∀ j : {j : J // j ≠ b}, f (X ⟨(a,j.val), fun e => j.property (congrArg Prod.snd e)⟩) =
      1 ⊗ₜ[K] X j) := by
  have he : f = tensorChartMap K a b := by
    ext ij
    rw [h, tensorChartMap_X]
    rfl
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [he]
    exact tensorChartSpec_closed K a b
  · intro i
    rw [h]
    simp [tensorRatio, pivotRatio, i.property]
  · intro j
    rw [h]
    simp [tensorRatio, pivotRatio, j.property]
theorem tensorChart_join :
    (productChartEquiv K a b).toAlgHom.comp (tensorChartMap K a b) = chartMap K a b := by
  apply AlgHom.ext
  intro p
  exact (productChartEquiv K a b).apply_symm_apply (chartMap K a b p)
theorem tensorChartSpec_square :
    Spec.map (CommRingCat.ofHom (productChartEquiv K a b).toRingHom) ≫
      tensorChartSpec K a b = chartSpec K a b := by
  unfold tensorChartSpec chartSpec
  rw [← Spec.map_comp]
  exact congrArg (fun f : MvPolynomial {ij : I × J // ij ≠ (a,b)} K →ₐ[K]
      MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K =>
    Spec.map (CommRingCat.ofHom f.toRingHom)) (tensorChart_join K a b)
end Q484.Height.SegreChart
