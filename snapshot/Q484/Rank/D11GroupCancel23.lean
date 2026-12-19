import Q484.Rank.D11Subscheme
import Q484.Rank.ClosedGroupObject

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

set_option maxHeartbeats 1500000 in
theorem d11GroupCancel23 {S : Scheme.{0}} {X A : Over S}
    [GrpObj A] [IsCommMonObj A] (i : X ⟶ A) [IsClosedImmersion i.left]
    [AlgebraicGeometry.IsReduced (𝟙_ (Over S)).left]
    [AlgebraicGeometry.IsReduced X.left]
    [AlgebraicGeometry.IsReduced (X ⊗ X).left]
    (hu : Set.range (1 : 𝟙_ (Over S) ⟶ A).left ⊆ Set.range i.left)
    (hi : Set.range (i⁻¹).left ⊆ Set.range i.left)
    (hm : Set.range ((fst X X ≫ i) * (snd X X ≫ i)).left ⊆ Set.range i.left) :
    ∃ (_ : GrpObj X) (_ : IsCommMonObj X), IsMonHom i := by
  have hmono : Mono i := by
    constructor
    intro Y a b he
    apply Over.OverMorphism.ext
    apply (cancel_mono i.left).mp
    exact congrArg (fun g : Y ⟶ A => g.left) he
  obtain ⟨e, he⟩ := d11ClosedLiftRange i (1 : 𝟙_ (Over S) ⟶ A) hu
  obtain ⟨v, hv⟩ := d11ClosedLiftRange i i⁻¹ hi
  obtain ⟨m, hmul⟩ := d11ClosedLiftRange i ((fst X X ≫ i) * (snd X X ≫ i)) hm
  exact closedGroupObject i e m v he hmul hv

#print axioms d11GroupCancel23
end Q484.Rank
