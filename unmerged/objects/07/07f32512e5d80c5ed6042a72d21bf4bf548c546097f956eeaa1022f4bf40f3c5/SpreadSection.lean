import Q484.HeightFull.SpreadPoint

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
namespace Q484.Height

variable {K : Type} [Field K] [NumberField K]

theorem spread_section_outside (X : Over (Spec (.of (𝓞 K)))) [LocallyOfFiniteType X.hom]
    (x : Spec (.of K) ⟶ X.left)
    (hx : x ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) :
    ∃ S : Finset ℕ, (∀ l ∈ S, Nat.Prime l) ∧ ∀ l : ℕ, l.Prime → l ∉ S →
      ∀ {O H : Type} [CommRing O] [IsLocalRing O] [CharP (ResidueField O) l] [Field H]
      (base : 𝓞 K →+* O) (j : O →+* H) (k : K →+* H),
      Function.Injective j → (∀ r : 𝓞 K, j (base r) = k r) →
      ∃ y : Over.mk (𝟙 (Spec (.of O))) ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom base))).obj X,
        Spec.map (CommRingCat.ofHom j) ≫ y.left ≫
          pullback.fst X.hom (Spec.map (CommRingCat.ofHom base)) =
        Spec.map (CommRingCat.ofHom k) ≫ x := by
  obtain ⟨S, hS, spread⟩ := spread_point_outside X.hom x hx
  refine ⟨S, hS, ?_⟩
  intro l hl hs O H _ _ _ _ base j k hj compat
  obtain ⟨a, ha, he⟩ := spread l hl hs base j k hj compat
  have hw : a ≫ X.hom = 𝟙 _ ≫ Spec.map (CommRingCat.ofHom base) := by
    rw [Category.id_comp, ha]
  refine ⟨Over.homMk (pullback.lift a (𝟙 _) hw) (pullback.lift_snd _ _ _), ?_⟩
  change Spec.map (CommRingCat.ofHom j) ≫ pullback.lift a (𝟙 _) hw ≫ pullback.fst _ _ = _
  rw [pullback.lift_fst, he]

end Q484.Height
