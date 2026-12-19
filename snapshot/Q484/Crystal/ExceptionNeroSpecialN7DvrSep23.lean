import Q484.Crystal.ExceptionNeroSpecialN7Sep23

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal.NeroFirstCopy

variable (R K : Type) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]

noncomputable def specialN7Generic23 :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⟶
      Over.mk (𝟙 (Spec (.of R))) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) (Category.comp_id _)

theorem specialN7DvrSep23 (T : Over (Spec (.of R))) [IsSeparated T.hom] :
    Function.Injective (fun t : Over.mk (𝟙 (Spec (.of R))) ⟶ T =>
      specialN7Generic23 R K ≫ t) := by
  letI : IsDominant (specialN7Generic23 R K).left := by
    constructor
    change DenseRange (PrimeSpectrum.comap (algebraMap R K))
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    intro x hx
    have h : algebraMap R K x = 0 := hx
    have h₀ : x = 0 := IsFractionRing.injective R K (h.trans (map_zero _).symm)
    rw [h₀]
    exact Ideal.zero_mem _
  letI : AlgebraicGeometry.IsReduced (Over.mk (𝟙 (Spec (.of R)))).left := by
    change AlgebraicGeometry.IsReduced (Spec (.of R))
    infer_instance
  exact specialN7Sep23 (T := T) (specialN7Generic23 R K)

#print axioms specialN7DvrSep23
end Q484.Crystal.NeroFirstCopy
