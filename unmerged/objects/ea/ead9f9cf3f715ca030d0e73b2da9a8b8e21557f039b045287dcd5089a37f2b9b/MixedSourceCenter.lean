import Q484.ChartPhysical.MixedGridCenter
import Q484.Mixed.Ordered
import Q484.Readout.GaloisJet
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.ChartPhysical
open Q484.Mixed Q484.Readout Q484.Main Q484.Geometry Q484.ReceivingFull
noncomputable section
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
variable {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    [Algebra F L] [IsScalarTower K F L] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {n dim l N : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]

theorem sourceBlock {ι₀ B G : Type} [Fintype ι₀] [DecidableEq ι₀] [AddCommGroup B] [Group G]
    [DistribMulAction G B] (Q : B) (label : (ι₀ → ZMod N) →+ B)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (hf : ∀ g : G, g • (N • Q) = N • Q)
    (g : G) (x : FullGrid ι₀ N) (j : Option ι₀) :
    g • gridBlock Q label x j = gridBlock Q label (fullGridPerm label hi ho Q hf g x) j := by
  cases j with
  | none =>
    change g • (x.1.val • Q + label x.2.1) =
      x.1.val • Q + label (torsionAction label hi ho g x.2.1 +
        x.1.val • shiftLabel label ho Q hf g)
    rw [smul_add, smul_comm g x.1.val, map_add, map_nsmul, label_torsionAction,
      label_shiftLabel, smul_sub]
    abel
  | some i => exact (label_torsionAction label hi ho g (x.2.2 i)).symm

theorem mixedSourceCenter (e : Fin dim ≃ Fin n ⊕ T)
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (exp : V →+ fieldRows E.total ℂ) (basis : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (σ : L →ₐ[K] ℂ) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T (restrictPoints E.total (embeddingArrow σ))
      σ.toRingHom (vectorTower E T F L (label w)) =
      periodValue (complexProductExp (exp.comp basis.toLinearMap.toAddMonoidHom)) N w)
    (Q : vectorPoints E T F) (U : V)
    (hQ : restrictPoints E.total (embeddingArrow σ) (vectorTower E T F L Q).1 = exp ((N:ℂ)⁻¹ • U))
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q)
    (g : F ≃ₐ[K] F) (τ : F →ₐ[K] ℂ) (hτ : ∀ x, τ x = σ (algebraMap F L (g x)))
    (y : FullGrid (Fin n ⊕ T) N) :
    letI := vectorAction E T F
    let c := fun j => (Q484.FourierCut.gridPoint
      (fullGridEquiv _ N (fullGridPerm label hi ho Q hf g y) ∘ ιe) j : ℂ)
    c ((mixedDirectionIndex e ιe).symm (.inl ())) = (y.1.val : ℂ) / N ∧
    ∀ j : Option (Fin dim), exp (basis (c ∘ mixedBlock e (mixedDirectionIndex e ιe) j) +
      if j = none then c ((mixedDirectionIndex e ιe).symm (.inl ())) • U else 0) =
      restrictPoints E.total (embeddingArrow τ) (gridBlock Q label y (j.map e)).1 := by
  letI := vectorAction E T F
  intro c
  have hmark : c ((mixedDirectionIndex e ιe).symm (.inl ())) = (y.1.val : ℂ) / N := by
    simp only [c, mixedDirectionIndex_mark, Q484.FourierCut.gridPoint,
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
  let p := fullGridPerm label hi ho Q hf g y
  let emb := (restrictPoints E.total (embeddingArrow σ)).comp
    ((AddMonoidHom.fst _ _).comp (vectorTower E T F L))
  have hv (v : Fin n ⊕ T → ZMod N) :
      exp (basis (fun i : Fin n => ((v (.inl i)).val : ℂ) / N)) = emb (label v) := by
    have h := congrArg Prod.fst (hlab v)
    change emb (label v) = exp (basis (fun i : Fin n => (((v (.inl i)).val : ℤ) : ℂ) / N)) at h
    simpa only [Int.cast_natCast] using h.symm
  have hx (j : Option (Fin n ⊕ T)) :
      restrictPoints E.total (embeddingArrow τ) (gridBlock Q label y j).1 =
        emb (gridBlock Q label p j) := by
    unfold p
    rw [← sourceBlock Q label hi ho hf g y j]
    change Additive.ofMul (embeddingArrow τ ≫ (gridBlock Q label y j).1.toMul) =
      Additive.ofMul (embeddingArrow σ ≫ towerArrow K F L ≫ galoisArrow g ≫ (gridBlock Q label y j).1.toMul)
    rw [← ha, Category.assoc, Category.assoc]
  refine ⟨hmark,?_⟩
  intro j
  rw [hx]
  cases j with
  | none =>
    rw [if_pos rfl, hmark, map_add]
    have hc : exp (basis (c ∘ mixedBlock e (mixedDirectionIndex e ιe) none)) = emb (label p.2.1) := by
      simp only [c, Function.comp_def, mixedDirectionBlock_none, Q484.FourierCut.gridPoint,
        Equiv.apply_symm_apply, fullGridEquiv_inr, gridBlockEquiv_inl,
        Complex.ofReal_div, Complex.ofReal_natCast]
      exact hv p.2.1
    rw [hc]
    change _ = emb (y.1.val • Q + label p.2.1)
    have hu : emb Q = exp ((N:ℂ)⁻¹ • U) := hQ
    rw [map_add, map_nsmul, hu, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      ← div_eq_mul_inv, add_comm]
  | some j =>
    rw [if_neg (by simp), add_zero]
    simp only [Option.map_some, gridBlock, c, Function.comp_def, mixedDirectionBlock_some,
      Q484.FourierCut.gridPoint, Equiv.apply_symm_apply, fullGridEquiv_inr,
      gridBlockEquiv_inr, Complex.ofReal_div, Complex.ofReal_natCast]
    exact hv (p.2.2 (e j))

#print axioms mixedSourceCenter
end
end Q484.QuantTheta
