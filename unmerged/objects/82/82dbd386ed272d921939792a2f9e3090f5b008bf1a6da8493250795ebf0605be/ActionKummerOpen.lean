import Q484.HeightFull.OpenImage

namespace Q484.Height
open WeierstrassCurve.Affine

variable {I K : Type} [Field K] (W : WeierstrassCurve.Affine K)
    (L : Type) [Field L] [Algebra K L] [DecidableEq L] [DecidableEq K]
local notation "El" => Point (W.baseChange L)

/-- Bertrand, Theorem 5.2, supplies relative openness over the full torsion
field for the smallest abelian subvariety containing a positive multiple.
The identification of this subvariety with the full product is separate. -/
theorem markedDivisionTower_open_of_Bertrand (P : I → W.Point)
    (q : Nat.Primes → ℕ → I → El)
    (hq : ∀ l i, l.val • q l 0 i = weierstrassBasePoint W L (P i))
    (step : ∀ l n i, l.val • q l (n+1) i = q l n i)
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : El => m • a))
    (H : AddSubgroup (I → El)) (full : H = ⊤)
    (relative : letI : TopologicalSpace El := ⊥
                ∃ V : Set (adelicTate I El), IsOpen V ∧
                  ((adelicKummerMap W L P q hq step).range : Set (adelicTate I El)) =
                    V ∩ {x | ∀ l n, x.val l n ∈ H}) :
    letI : TopologicalSpace El := ⊥
    IsOpen ((adelicKummerMap W L P (markedDivisionTower W P div)
      (markedDivisionTower_start W P div) (markedDivisionTower_step W P div)).range :
      Set (adelicTate I El)) := by
  refine markedDivisionTower_open_of_open W L P q hq step ?_ div
  letI : TopologicalSpace El := ⊥
  obtain ⟨V,hV,he⟩ := relative
  rw [he,full]
  simpa using hV

#print axioms markedDivisionTower_open_of_Bertrand
end Q484.Height
