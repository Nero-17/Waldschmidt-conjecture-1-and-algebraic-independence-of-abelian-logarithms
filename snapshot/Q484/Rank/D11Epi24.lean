import Q484.Rank.D11Reverse23
import Mathlib.AlgebraicGeometry.Sites.Fpqc

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1800000

theorem d11Epi24 (W P : AbelianVariety ℚ) (a : W.variety ⟶ P.variety)
    [IsFinite a.left] [Flat a.left] : Epi a := by
  have := W.connected_base
  have := P.connected_base
  have := LocallyOfFiniteType.isLocallyNoetherian P.variety.hom
  have : LocallyOfFinitePresentation a.left :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hc : IsClopen (Set.range a.left) := by
    rw [← Set.image_univ]
    exact ⟨a.left.isClosedMap _ isClosed_univ, a.left.isOpenMap _ isOpen_univ⟩
  have : Surjective a.left :=
    ⟨Set.range_eq_univ.mp (hc.eq_univ (Set.range_nonempty _))⟩
  have : EffectiveEpi a.left := inferInstance
  constructor
  intro Z f g h
  apply Over.OverMorphism.ext
  apply (cancel_epi a.left).mp
  exact congrArg (fun k : W.variety ⟶ Z => k.left) h

theorem d11ReverseFiniteFlat24 (W P : AbelianVariety ℚ)
    (a : W.variety ⟶ P.variety) [IsMonHom a] [IsFinite a.left] [Flat a.left]
    (u : P.variety ⟶ W.variety) (n : ℕ) (h : a ≫ u = W.multiplication n) :
    u ≫ a = P.multiplication n := by
  letI := d11Epi24 W P a
  exact d11Reverse23 W P a u n h

#print axioms d11ReverseFiniteFlat24
end Q484.Rank
