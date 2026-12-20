import Q484.ChartPhysical.MixedDirectionsBlock
import Q484.MixedFull.TorusGridGalois
import Q484.Readout.GridTube
import Q484.Readout.ConjugateTower

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ChartPhysical
open Q484.Mixed Q484.Readout Q484.Main Q484.Geometry Q484.ReceivingFull
noncomputable section
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
variable {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    [Algebra F L] [IsScalarTower K F L] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {n dim l N : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]

theorem mixedGridCenter (e : Fin dim ≃ Fin n ⊕ T)
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (exp : V →+ fieldRows E.total ℂ) (basis : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (σ : L →ₐ[K] ℂ) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T (restrictPoints E.total (embeddingArrow σ))
      σ.toRingHom (vectorTower E T F L (label w)) =
      periodValue (complexProductExp (exp.comp basis.toLinearMap.toAddMonoidHom)) N w)
    (g : F ≃ₐ[K] F) (τ : F →ₐ[K] ℂ) (hτ : ∀ x, τ x = σ (algebraMap F L (g x)))
    (p : Equiv.Perm (Fin n ⊕ T → ZMod N))
    (hp : ∀ v, label (p v) = vectorAct E T g (label v))
    (y : FullGrid (Fin n ⊕ T) N) :
    let c := fun j => (Q484.FourierCut.gridPoint
      (fullGridEquiv _ N (torusCenterPerm p y) ∘ ιe) j : ℂ)
    c ((mixedDirectionIndex e ιe).symm (.inl ())) = (y.1.val : ℂ) / N ∧
    ∀ j : Option (Fin dim), exp (basis (c ∘ mixedBlock e (mixedDirectionIndex e ιe) j)) =
      restrictPoints E.total (embeddingArrow τ) (gridBlock 0 label y (j.map e)).1 := by
  intro c
  constructor
  · simp only [c, mixedDirectionIndex_mark, Q484.FourierCut.gridPoint,
      Function.comp_apply, Equiv.apply_symm_apply, fullGridEquiv_inl,
      Complex.ofReal_div, Complex.ofReal_natCast]
    <;> rfl
  have ha : embeddingArrow σ ≫ towerArrow K F L ≫ galoisArrow g = embeddingArrow τ := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F L)) ≫
      Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom) =
        Spec.map (CommRingCat.ofHom τ.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    exact (hτ a).symm
  have hv (v : Fin n ⊕ T → ZMod N) :
      exp (basis (fun i : Fin n => (((p v) (.inl i)).val : ℂ) / N)) =
        restrictPoints E.total (embeddingArrow τ) (label v).1 := by
    have h := congrArg Prod.fst (hlab (p v))
    rw [hp] at h
    change Additive.ofMul (embeddingArrow σ ≫ towerArrow K F L ≫ galoisArrow g ≫
      (label v).1.toMul) =
        exp (basis (fun i : Fin n => ((((p v) (.inl i)).val : ℤ) : ℂ) / N)) at h
    change _ = Additive.ofMul (embeddingArrow τ ≫ (label v).1.toMul)
    rw [← ha, Category.assoc, Category.assoc]
    simpa only [Int.cast_natCast] using h.symm
  rintro (_ | j)
  · simp only [Option.map_none, gridBlock, smul_zero, zero_add, c,
      Function.comp_def, mixedDirectionBlock_none, Q484.FourierCut.gridPoint,
      Equiv.apply_symm_apply, fullGridEquiv_inr, gridBlockEquiv_inl,
      Complex.ofReal_div, Complex.ofReal_natCast]
    exact hv y.2.1
  · simp only [Option.map_some, gridBlock, c, Function.comp_def, mixedDirectionBlock_some,
      Q484.FourierCut.gridPoint, Equiv.apply_symm_apply, fullGridEquiv_inr,
      gridBlockEquiv_inr, Complex.ofReal_div, Complex.ofReal_natCast]
    exact hv (y.2.2 (e j))

#print axioms mixedGridCenter
end
end Q484.ChartPhysical
