import Q484.SignedFull.DirectPsiManyRawInitial
namespace Q484.Signed.Direct
variable {I K₀ : Type} [Field K₀] [NumberField K₀] (F : Type) [Field F] [NumberField F]
    [Algebra K₀ F] (E : I → WeierstrassCurve ℚ)
    (fixed : (Fin 2 ⊕ Fin 2) → WeierstrassCurve K₀)

noncomputable def psiManyModelMap : PsiAxis I → WeierstrassCurve F :=
  Sum.elim (fun i => (E i).map (algebraMap ℚ F)) (fun j => (fixed j).map (algebraMap K₀ F))

theorem psiManyModelMap_spec (g : PsiAxis I → K₀)
    (h1 : ∀ i, IsIntegral ℤ (E i).a₁)
    (h2 : ∀ i, IsIntegral ℤ (E i).a₂)
    (h3 : ∀ i, IsIntegral ℤ (E i).a₃)
    (h4 : ∀ i, IsIntegral ℤ (E i).a₄)
    (h6 : ∀ i, IsIntegral ℤ (E i).a₆)
    (hf1 : ∀ i, IsIntegral ℤ (fixed i).a₁)
    (hf2 : ∀ i, IsIntegral ℤ (fixed i).a₂)
    (hf3 : ∀ i, IsIntegral ℤ (fixed i).a₃)
    (hf4 : ∀ i, IsIntegral ℤ (fixed i).a₄)
    (hf6 : ∀ i, IsIntegral ℤ (fixed i).a₆)
    (hleft : ∀ i, g (.inl i) = algebraMap ℚ K₀ ((E i).c₄/12))
    (hright : ∀ j, g (.inr j) = (fixed j).c₄/12) :
    let E₁ := psiManyModelMap F E fixed
    let g₂ := fun t => algebraMap K₀ F (g t)
    (∀ i, IsIntegral ℤ (E₁ i).a₁) ∧
    (∀ i, IsIntegral ℤ (E₁ i).a₂) ∧
    (∀ i, IsIntegral ℤ (E₁ i).a₃) ∧
    (∀ i, IsIntegral ℤ (E₁ i).a₄) ∧
    (∀ i, IsIntegral ℤ (E₁ i).a₆) ∧
    (∀ i, g₂ i = (E₁ i).c₄/12) ∧
    (∀ i, g₂ (.inl i) = algebraMap ℚ F ((E i).c₄/12)) := by
  intro E₁ g₂
  have hm (i : I) : g₂ (.inl i) = algebraMap ℚ F ((E i).c₄/12) := by
    dsimp only [g₂]
    rw [hleft, ← IsScalarTower.algebraMap_apply ℚ K₀ F]
  refine ⟨?_,?_,?_,?_,?_,?_,hm⟩
  · rintro (i|j)
    · exact IsIntegral.map (algebraMap ℚ F).toIntAlgHom (h1 i)
    · exact IsIntegral.map (algebraMap K₀ F).toIntAlgHom (hf1 j)
  · rintro (i|j)
    · exact IsIntegral.map (algebraMap ℚ F).toIntAlgHom (h2 i)
    · exact IsIntegral.map (algebraMap K₀ F).toIntAlgHom (hf2 j)
  · rintro (i|j)
    · exact IsIntegral.map (algebraMap ℚ F).toIntAlgHom (h3 i)
    · exact IsIntegral.map (algebraMap K₀ F).toIntAlgHom (hf3 j)
  · rintro (i|j)
    · exact IsIntegral.map (algebraMap ℚ F).toIntAlgHom (h4 i)
    · exact IsIntegral.map (algebraMap K₀ F).toIntAlgHom (hf4 j)
  · rintro (i|j)
    · exact IsIntegral.map (algebraMap ℚ F).toIntAlgHom (h6 i)
    · exact IsIntegral.map (algebraMap K₀ F).toIntAlgHom (hf6 j)
  · rintro (i|j)
    · rw [hm]
      simp only [E₁, psiManyModelMap, Sum.elim_inl, WeierstrassCurve.map_c₄, map_div₀, map_ofNat]
    · simp only [g₂, hright, E₁, psiManyModelMap, Sum.elim_inr, WeierstrassCurve.map_c₄,
        map_div₀, map_ofNat]
#print axioms psiManyModelMap_spec
end Q484.Signed.Direct
