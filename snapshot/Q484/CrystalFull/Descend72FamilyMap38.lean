import Q484.CrystalFull.Descend72FamilyChosen34

namespace Q484.CrystalFull
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry

theorem descend72FamilyMap38 {L : Type} [Field L] (C : ValuationSubring L)
    (U N : WeierstrassCurve C)
    {S X T : Scheme.{0}} (f : Spec (.of ↥C) ⟶ S)
    (a : X ⟶ S) (b : T ⟶ S) (g : X ⟶ T) (hg : g ≫ b = a)
    (u : Spec (.of U.toAffine.CoordinateRing) ⟶ X)
    (v : Spec (.of N.toAffine.CoordinateRing) ⟶ T)
    (hu : u ≫ a = Spec.map (CommRingCat.ofHom
      (algebraMap C U.toAffine.CoordinateRing)) ≫ f)
    (hv : v ≫ b = Spec.map (CommRingCat.ofHom
      (algebraMap C N.toAffine.CoordinateRing)) ≫ f) :
    ∃ (m : pullback a f ⟶ pullback b f)
      (j : Spec (.of U.toAffine.CoordinateRing) ⟶ pullback a f)
      (l : Spec (.of N.toAffine.CoordinateRing) ⟶ pullback b f),
      m ≫ pullback.fst b f = pullback.fst a f ≫ g ∧
      m ≫ pullback.snd b f = pullback.snd a f ∧
      j ≫ pullback.fst a f = u ∧ l ≫ pullback.fst b f = v ∧
      j ≫ m ≫ pullback.snd b f = Spec.map (CommRingCat.ofHom
        (algebraMap C U.toAffine.CoordinateRing)) ∧
      l ≫ pullback.snd b f = Spec.map (CommRingCat.ofHom
        (algebraMap C N.toAffine.CoordinateRing)) := by
  have h : (pullback.fst a f ≫ g) ≫ b = pullback.snd a f ≫ f := by
    rw [Category.assoc, hg, pullback.condition]
  refine ⟨pullback.lift _ _ h, pullback.lift _ _ hu, pullback.lift _ _ hv,
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _,
    pullback.lift_fst _ _ _, ?_, pullback.lift_snd _ _ _⟩
  rw [pullback.lift_snd, pullback.lift_snd]

#print axioms descend72FamilyMap38
end Q484.CrystalFull
