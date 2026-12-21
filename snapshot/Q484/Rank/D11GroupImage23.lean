import Q484.Rank.D11GroupSources23
import Q484.Rank.BaseDense

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Q484.Geometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem d11GeometricRange23 {X Y Z : Over (Spec (.of ℚ))}
    (i : X ⟶ Z) [IsClosedImmersion i.left] (g : Y ⟶ Z)
    [LocallyOfFiniteType Y.hom]
    (h : ∀ y : Over.mk (fieldSpecMap ℚ Ω) ⟶ Y,
      ∃ x : Over.mk (fieldSpecMap ℚ Ω) ⟶ X, x ≫ i = y ≫ g) :
    Set.range g.left ⊆ Set.range i.left := by
  have hf : Flat (fieldSpecMap ℚ Ω) ∧ Surjective (fieldSpecMap ℚ Ω) := by
    apply (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap ℚ Ω))).mpr
    change (algebraMap ℚ Ω).FaithfullyFlat
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  obtain ⟨_, _⟩ := hf
  let B := Over.mk (pullback.snd Y.hom (fieldSpecMap ℚ Ω))
  have : LocallyOfFiniteType B.hom := by
    change LocallyOfFiniteType (pullback.snd Y.hom (fieldSpecMap ℚ Ω))
    infer_instance
  let π := pullback.fst Y.hom (fieldSpecMap ℚ Ω)
  have hs : Surjective π := by unfold π; infer_instance
  rintro _ ⟨y, rfl⟩
  obtain ⟨surj⟩ := hs
  obtain ⟨z, rfl⟩ := surj y
  have hc := (Scheme.Hom.isClosedEmbedding i.left).isClosed_range.preimage
    (π ≫ g.left).continuous
  refine (closure_minimal ?_ hc) (denseRange_pointSupport B z)
  rintro _ ⟨q, rfl⟩
  have hw : q.left ≫ pullback.snd Y.hom (fieldSpecMap ℚ Ω) = 𝟙 _ := Over.w q
  have hy : (q.left ≫ π) ≫ Y.hom = fieldSpecMap ℚ Ω := by
    unfold π
    rw [Category.assoc, pullback.condition, ← Category.assoc, hw, Category.id_comp]
  obtain ⟨x, hx⟩ := h (Over.homMk (q.left ≫ π) hy)
  exact ⟨x.left (⊥ : PrimeSpectrum Ω),
    congrArg (fun f : Over.mk (fieldSpecMap ℚ Ω) ⟶ Z =>
      f.left (⊥ : PrimeSpectrum Ω)) hx⟩

theorem d11GroupImage23 (A : AbelianVariety ℚ) {X : Over (Spec (.of ℚ))}
    (i : X ⟶ A.variety) [IsClosedImmersion i.left]
    [Flat X.hom] [GeometricallyReduced X.hom]
    (H : AddSubgroup (A.pointsOver Ω))
    (hr : ∀ x : A.pointsOver Ω, x ∈ H ↔
      ∃ y : Over.mk (fieldSpecMap ℚ Ω) ⟶ X, y ≫ i = x.toMul) :
    ∃ (_ : GrpObj X) (_ : IsCommMonObj X), IsMonHom i := by
  have ht : LocallyOfFiniteType X.hom := by rw [← Over.w i]; infer_instance
  have hp : LocallyOfFiniteType (X ⊗ X).hom := by
    change LocallyOfFiniteType (pullback.fst X.hom X.hom ≫ X.hom)
    infer_instance
  have hu : LocallyOfFiniteType (𝟙_ (Over (Spec (.of ℚ)))).hom := by
    change LocallyOfFiniteType (𝟙 (Spec (.of ℚ)))
    infer_instance
  have mem (y : Over.mk (fieldSpecMap ℚ Ω) ⟶ X) :
      Additive.ofMul (y ≫ i) ∈ H := (hr _).mpr ⟨y,rfl⟩
  apply d11GroupSources23 i
  · apply d11GeometricRange23
    intro y
    rw [MonObj.comp_one]
    exact (hr 0).mp H.zero_mem
  · apply d11GeometricRange23
    intro y
    rw [GrpObj.comp_inv]
    exact (hr _).mp (H.neg_mem (mem y))
  · apply d11GeometricRange23
    intro y
    rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc]
    exact (hr _).mp (H.add_mem (mem (y ≫ fst X X)) (mem (y ≫ snd X X)))

#print axioms d11GroupImage23
end Q484.Rank
