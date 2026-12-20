import Q484.Height.WeierstrassAdele

namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine

theorem cm_division_tower_of_divisible
    {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K) (P : I → W.Point)
    (div : ∀ n : ℕ, 0 < n →
      Function.Surjective (fun z : Point (W.baseChange L) => n • z)) :
    ∃ tower : Nat.Primes → ℕ → I → Point (W.baseChange L),
      (∀ l j, l.val • tower l 0 j = weierstrassBasePoint W L (P j)) ∧
      (∀ m k i, m.val • tower m (k+1) i = tower m k i) := by
  exact exists_weierstrass_division_tower (E := W) (L := L) (P := P)
    (fun l => div l.val l.property.pos)

end Q484.JointCrystal
