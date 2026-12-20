import Q484.HeightFull.ActualPolarCoverFiveCases
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
local notation "σ" => A.variety.hom
theorem actualBostKernelOriginOpen (D : (pullback σ σ).Opens)
    (h : polarPairIn (A:=A) D 0 0) :
    ∃ p : Spec (.of K) ⟶ D.toScheme,
      p ≫ D.ι = (lift (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety)
        (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety)).left := by
  let o : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety := 1
  let r := fieldPointArrow K ℂ
  have ho : r ≫ o = (0 : A.pointsOver ℂ).toMul := MonObj.comp_one r
  obtain ⟨t,ht⟩ := h
  have hh : r ≫ lift o o = lift (0 : A.pointsOver ℂ).toMul (0 : A.pointsOver ℂ).toMul := by
    ext <;> simp only [Category.assoc,lift_fst,lift_snd,ho]
  have he : t ≫ D.ι = r.left ≫ (lift o o).left :=
    ht.trans (congrArg (fun f => f.left) hh.symm)
  have hr : Set.range (lift o o).left ⊆ Set.range D.ι := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum K) x (r.left (⊥ : PrimeSpectrum ℂ))]
    exact ⟨t (⊥ : PrimeSpectrum ℂ),congrArg (fun f : Spec (.of ℂ) ⟶ (pullback σ σ) =>
      f (⊥ : PrimeSpectrum ℂ)) he⟩
  exact ⟨IsOpenImmersion.lift D.ι (lift o o).left hr,IsOpenImmersion.lift_fac _ _ _⟩

#print axioms actualBostKernelOriginOpen
end
end Q484.HeightFull



