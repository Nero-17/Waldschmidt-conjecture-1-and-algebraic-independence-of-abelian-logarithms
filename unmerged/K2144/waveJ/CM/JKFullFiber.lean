import JKFullLabels
import JCMFiber

namespace Q484.JointCrystal

theorem full_division_fiber (F : Type*) [Field F] [CharZero F]
    {E V G K B S T : Type*} [AddCommGroup V] [AddCommGroup G]
    [AddCommGroup E] [AddCommGroup K] [AddCommGroup B] [Finite S] [Finite T]
    (p : V →+ G) (onto : Function.Surjective p) [Module F p.ker]
    (n : ℕ) (hn : 0 < n) (ι : K →+ G) (π : G →+ B)
    (inj : Function.Injective ι)
    (exactness : ∀ g : G, π g = 0 ↔ ∃ k : K, ι k = g)
    (s : localTorsion n B →+ G) (split : ∀ b, π (s b) = b.val)
    (kernelLabel : {x : K // n • x = 0} ≃ S)
    (baseLabel : {x : B // n • x = 0} ≃ T)
    (j : E →+ V) (embedding : Function.Injective j)
    (algebraicLabel : {x : E // n • x = 0} ≃ S × T)
    (div : Function.Surjective (fun x : E => n • x))
    (x : E) (y : V) (hy : n • y = j x) :
    ∃! z : E, n • z = x ∧ j z = y :=
  cm_fiber_of_equal_labels j embedding n algebraicLabel
    (fullTorsionLabels F p onto n hn ι π inj exactness s split kernelLabel baseLabel)
    div x y hy

end Q484.JointCrystal
