import JTHeightProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open scoped TensorProduct
namespace Q484.Height.SegreChart

private theorem pivotSpecCongr {A B : Type} [CommRing A] [CommRing B]
    {f g : CommRingCat.of A ⟶ CommRingCat.of B}
    (h : ∀ x : A, f.hom x = g.hom x) : Spec.map f = Spec.map g := by
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext h

variable {I J : Type} (K : Type) [Field K] (a : I) (b : J)

noncomputable def pivotTensorIso :=
  pullbackSpecIso K (MvPolynomial {i : I // i ≠ a} K) (MvPolynomial {j : J // j ≠ b} K)

noncomputable def pivotSumIso :
    Spec (.of (MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K)) ≅
      Spec (.of (MvPolynomial {i : I // i ≠ a} K ⊗[K] MvPolynomial {j : J // j ≠ b} K)) where
  hom := Spec.map (CommRingCat.ofHom (productChartEquiv K a b).toRingHom)
  inv := Spec.map (CommRingCat.ofHom (productChartEquiv K a b).symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← Spec.map_id]
    apply pivotSpecCongr
    intro x
    exact (productChartEquiv K a b).apply_symm_apply x
  inv_hom_id := by
    rw [← Spec.map_comp, ← Spec.map_id]
    apply pivotSpecCongr
    intro x
    exact (productChartEquiv K a b).symm_apply_apply x

noncomputable def pivotPullbackIso :=
  pivotSumIso K a b ≪≫ (pivotTensorIso K a b).symm

theorem pivotPullbackIso_fst :
    (pivotPullbackIso K a b).hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom
        (rename (R := K) (Sum.inl : {i : I // i ≠ a} →
          {i : I // i ≠ a} ⊕ {j : J // j ≠ b})).toRingHom) := by
  simp only [pivotPullbackIso, pivotTensorIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, pullbackSpecIso_inv_fst]
  change Spec.map (CommRingCat.ofHom (productChartEquiv K a b).toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  apply pivotSpecCongr
  intro p
  exact productChartEquiv_left K a b p

theorem pivotPullbackIso_snd :
    (pivotPullbackIso K a b).hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom
        (rename (R := K) (Sum.inr : {j : J // j ≠ b} →
          {i : I // i ≠ a} ⊕ {j : J // j ≠ b})).toRingHom) := by
  simp only [pivotPullbackIso, pivotTensorIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, pullbackSpecIso_inv_snd]
  change Spec.map (CommRingCat.ofHom (productChartEquiv K a b).toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  apply pivotSpecCongr
  intro p
  exact productChartEquiv_right K a b p

end Q484.Height.SegreChart
