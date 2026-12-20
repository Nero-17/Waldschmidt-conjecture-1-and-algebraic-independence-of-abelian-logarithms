import Q484.JointCrystal.ManyPairClassicalGrid
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry Q484.Readout WeierstrassCurve.Affine
open Q484.HeightFull Q484.AddChange Q484.Height.MarkedProjection Q484.Quant
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
theorem manyPairComplexChange {S K D : Type} [Field K] [NumberField K] [Field D]
    [Algebra K D] [DecidableEq D] [Algebra K ℂ] [Algebra D ℂ] [IsScalarTower K D ℂ]
    (M : Option S → ManyNodeVectorModel K) (g₂ g₃ : Option S → K)
    (R : ∀ i, MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ i))
    (betti : ∀ i, CurveBetti (markedShort (g₂ i) (g₃ i)) D)
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (hS : ∀ i, (E i).S = (R i.1).S)
    (hX : ∀ i, (E i).X = (R i.1).X)
    (hY : ∀ i, (E i).Y = (R i.1).Y)
    (uD : ∀ i, (M i).A.pointsOver ℂ ≃+ Point (((markedShort (g₂ i) (g₃ i)).baseChange D).baseChange ℂ))
    (b : ∀ i, (M i).A.pointsOver D ≃+ Point ((markedShort (g₂ i) (g₃ i)).baseChange D))
    (ha : ∀ i z, (R i).S z ≠ 0 → ∃ h, (betti i).exp z = .some ((R i).X z) ((R i).Y z / 2) h)
    (hz : ∀ i z, (R i).S z = 0 ↔ (betti i).exp z = 0)
    (hexp : ∀ i z, (betti i).exp z = uD i ((R i).projC z))
    (hcD : ∀ i a, uD i (restrictPoints (M i).A.variety (fieldTowerArrow K D ℂ) a) =
      complexPointEmbedding (markedShort (g₂ i) (g₃ i)) D (b i a))
    (F : Type) [Field F] [Algebra K F] [Algebra F D] [IsScalarTower K F D] [DecidableEq F]
    [Algebra F ℂ] [IsScalarTower K F ℂ] [IsScalarTower F D ℂ]
    (φ : ∀ i, (M i).A.pointsOver F →+ Point ((markedShort (g₂ i) (g₃ i)).baseChange F))
    (cast : ∀ i y, Point.map (W' := markedShort (g₂ i) (g₃ i)) (IsScalarTower.toAlgHom K F D) (φ i y) =
      b i (towerPoints K F D (M i).A.variety y)) :
    ∃ u : ∀ i : Option S × Fin 2, ℂ →+ Point (((markedShort (g₂ i.1) (g₃ i.1)).baseChange F).baseChange ℂ),
      (∀ i t, (E i).S t ≠ 0 → ∃ h, u i t = Point.some ((E i).X t) ((E i).Y t / 2) h) ∧
      (∀ i z, (E i).S z = 0 ↔ u i z = 0) ∧
      (∀ i z, u i z = bettiPointCast (bettiComplexEq (markedShort (g₂ i.1) (g₃ i.1)) F D) ((betti i.1).exp z)) ∧
      ∃ ρC : ∀ i, (M i).A.pointsOver ℂ ≃+ Point (((markedShort (g₂ i) (g₃ i)).baseChange F).baseChange ℂ),
      (∀ i y, ρC i (restrictPoints (M i).A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) y) =
        complexPointEmbedding (markedShort (g₂ i) (g₃ i)) F (φ i y)) ∧
      ∀ (i : Option S × Fin 2) z, ρC i.1 ((R i.1).projC z) = u i z := by
  let c := fun i => bettiPointCast (bettiComplexEq (markedShort (g₂ i) (g₃ i)) F D)
  refine ⟨fun i => (c i.1).toAddMonoidHom.comp (betti i.1).exp, ?_, ?_, fun _ _ => rfl,
    fun i => (uD i).trans (c i), ?_, ?_⟩
  · intro i t ht
    rw [hS] at ht
    obtain ⟨h, e⟩ := ha i.1 t ht
    rw [hX,hY]
    change ∃ h', c i.1 ((betti i.1).exp t) = Point.some _ _ h'
    rw [e]
    have h' : (((markedShort (g₂ i.1) (g₃ i.1)).baseChange F).baseChange ℂ).Nonsingular
        ((R i.1).X t) ((R i.1).Y t / 2) := by
      rw [← bettiComplexEq (markedShort (g₂ i.1) (g₃ i.1)) F D]
      exact h
    exact ⟨h', bettiPointCast_some _ rfl rfl h h'⟩
  · intro i z
    change (E i).S z = 0 ↔ c i.1 ((betti i.1).exp z) = 0
    rw [hS,hz,map_eq_zero_iff _ (c i.1).injective]
  · intro i y
    have eq : fieldTowerArrow K D ℂ ≫ towerArrow K F D = changeArrow (IsScalarTower.toAlgHom K F ℂ) := by
      apply Over.OverMorphism.ext
      change Spec.map (CommRingCat.ofHom (algebraMap D ℂ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap F D)) =
        Spec.map (CommRingCat.ofHom (algebraMap F ℂ))
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      ext x
      exact (IsScalarTower.algebraMap_apply F D ℂ x).symm
    have ep : restrictPoints (M i).A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) y =
        restrictPoints (M i).A.variety (fieldTowerArrow K D ℂ) (towerPoints K F D (M i).A.variety y) := by
      rw [← eq]
      exact congrArg Additive.ofMul (Category.assoc _ _ y.toMul)
    rw [ep,AddEquiv.trans_apply,hcD,← cast]
    exact bettiComplexPoint (markedShort (g₂ i) (g₃ i)) (L:=D) (φ i y)
  · intro i z
    exact congrArg (c i.1) (hexp i.1 z).symm
#print axioms manyPairComplexChange
end Q484.JointCrystal
