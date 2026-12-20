import Q484.HeightFull.ActionRankOpenCover

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull

theorem actionRankPullCover {R : Type} [CommRing R] {n : ℕ}
    (Y : Over (Spec (.of R))) (V : Fin n → Y.left.Opens) (s : R)
    (h : ∀ y : Y.left, s ∉ (Y.hom y).asIdeal → ∃ i, y ∈ V i)
    {Z : Scheme.{0}} (b : Z ⟶ Y.left)
    (hb : ∀ z : Z, s ∉ (Y.hom (b z)).asIdeal) :
    Surjective (Sigma.desc (fun i => (b ⁻¹ᵁ V i).ι)) := by
  apply (actionRankSigmaCover (fun i => (b ⁻¹ᵁ V i).ι)).mpr
  intro z
  obtain ⟨i, hi⟩ := h (b z) (hb z)
  exact ⟨i, ⟨z, hi⟩, rfl⟩

theorem actionRankPullUnit {R T : Type} [CommRing R] [CommRing T]
    (Y : Over (Spec (.of R))) (s : R) {Z : Scheme.{0}} (b : Z ⟶ Y.left)
    (a : Z ⟶ Spec (.of T)) (f : R →+* T) (hs : IsUnit (f s))
    (sq : b ≫ Y.hom = a ≫ Spec.map (CommRingCat.ofHom f)) :
    ∀ z : Z, s ∉ (Y.hom (b z)).asIdeal := by
  intro z
  rw [← Scheme.Hom.comp_apply, sq, Scheme.Hom.comp_apply]
  change f s ∉ (a z).asIdeal
  intro h
  exact (a z).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hs)

#print axioms actionRankPullCover
#print axioms actionRankPullUnit
end Q484.HeightFull
