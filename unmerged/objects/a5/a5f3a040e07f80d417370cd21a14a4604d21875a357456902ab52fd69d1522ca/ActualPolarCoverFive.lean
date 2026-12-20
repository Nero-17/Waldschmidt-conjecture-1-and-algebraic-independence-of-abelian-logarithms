import Q484.HeightFull.ActualPolarCoverFiveCases
import Q484.HeightFull.DescendDense
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
local notation "σ" => A.variety.hom

theorem actualPolarCoverTop (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom]
    (D : X.left.Opens)
    (h : ∀ p : Over.mk (fieldSpecMap K ℂ) ⟶ X, p.left (⊥ : PrimeSpectrum ℂ) ∈ D) :
    D = ⊤ := by
  refine top_unique ?_
  intro x _
  by_contra hx
  let W : TopologicalSpace.Closeds X.left := ⟨_,D.2.isClosed_compl⟩
  let j := (vanishingIdeal W).subschemeι
  have hr : Set.range j = ↑W := (vanishingIdeal W).range_subschemeι
  obtain ⟨z,hz⟩ := (show x ∈ Set.range j from hr.symm ▸ (show x ∈ (W : Set X.left) from hx))
  let Y := Over.mk (j ≫ X.hom)
  letI : LocallyOfFiniteType Y.hom := by
    change LocallyOfFiniteType ((vanishingIdeal W).subschemeι ≫ X.hom)
    infer_instance
  have hd := descendDense ℂ Y z
  obtain ⟨_,⟨p,rfl⟩⟩ := Set.nonempty_of_mem (mem_closure_iff.mp hd Set.univ isOpen_univ (Set.mem_univ _)).choose_spec.2
  have hnot : j (p.left (⊥ : PrimeSpectrum ℂ)) ∈ (W : Set X.left) := by
    rw [← hr]
    exact ⟨_,rfl⟩
  exact hnot (h (p ≫ Over.homMk j (by rfl)))

theorem actualPolarCoverFive {I J : Type}
    (B : I → (pullback σ σ).Opens) (C : J → (pullback σ σ).Opens)
    (all : ∀ P Q : A.pointsOver ℂ, ∃ k, polarPairIn (A := A) (Sum.elim B C k) P Q) :
    iSup (Sum.elim B C) = ⊤ := by
  letI := actualAffineCoordinateSmoothProduct A.variety A.variety
  apply actualPolarCoverTop (A.variety ⊗ A.variety)
  intro p
  obtain ⟨k,t,ht⟩ := all (Additive.ofMul (p ≫ fst _ _)) (Additive.ofMul (p ≫ snd _ _))
  have he : lift (p ≫ fst _ _) (p ≫ snd _ _) = p := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  change t ≫ (Sum.elim B C k).ι = (lift (p ≫ fst _ _) (p ≫ snd _ _)).left at ht
  rw [he] at ht
  apply (le_iSup (Sum.elim B C) k)
  rw [← ht]
  exact (t (⊥ : PrimeSpectrum ℂ)).property

#print axioms actualPolarCoverTop
#print axioms actualPolarCoverFive
end
end Q484.HeightFull
