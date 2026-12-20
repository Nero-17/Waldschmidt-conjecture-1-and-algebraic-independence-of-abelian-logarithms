import Q484.Height.WeierstrassAdele

namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]
  [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K)
local notation "El" => Point (W.baseChange L)

theorem cm_relative_of_bertrand_tower (P : I → W.Point)
    (tower : Nat.Primes → ℕ → I → El)
    (start : ∀ l j, l.val • tower l 0 j = weierstrassBasePoint W L (P j))
    (step : ∀ m k i, m.val • tower m (k+1) i = tower m k i)
    (H : AddSubgroup (I → El))
    (actual : letI : TopologicalSpace El := ⊥
              ∃ (q : Nat.Primes → ℕ → I → El)
                (hq : ∀ l j, l.val • q l 0 j = weierstrassBasePoint W L (P j))
                (hs : ∀ m k i, m.val • q m (k+1) i = q m k i)
                (V : Set (adelicTate I El)), IsOpen V ∧
                ((adelicKummerMap W L P q hq hs).range : Set (adelicTate I El)) =
                  V ∩ {x | ∀ l n, x.val l n ∈ H}) :
    letI : TopologicalSpace El := ⊥
    ∃ V : Set (adelicTate I El), IsOpen V ∧
      ((adelicKummerMap W L P tower start step).range : Set (adelicTate I El)) =
        V ∩ {x | ∀ l n, x.val l n ∈ H} := by
  letI : TopologicalSpace El := ⊥
  obtain ⟨q, hq, hs, V, hV, himage⟩ := actual
  refine ⟨V, hV, ?_⟩
  rw [adelicKummerMap_independent W L P tower start step q hq hs]
  exact himage

end Q484.JointCrystal
