import JKVector
import JKSection

namespace Q484.JointCrystal

noncomputable def vectorTorsionEquiv (F : Type*) [Field F] [CharZero F]
    {V G : Type*} [AddCommGroup V] [AddCommGroup G]
    (p : V →+ G) (onto : Function.Surjective p) [Module F p.ker]
    (n : ℕ) (hn : 0 < n) :
    {x : V // n • x = 0} ≃ {y : G // n • y = 0} := by
  let f : {x : V // n • x = 0} → {y : G // n • y = 0} :=
    fun x => ⟨p x.val, by rw [← map_nsmul, x.property, map_zero]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have hex := unique_vector_division_lift F p onto n hn 0 (p x.val)
      (by rw [← map_nsmul, x.property])
    have hxy : p x.val = p y.val := congrArg Subtype.val h
    exact Subtype.ext (hex.unique ⟨rfl, x.property⟩ ⟨hxy.symm, y.property⟩)
  · intro y
    obtain ⟨x, ⟨hx, ht⟩, _⟩ := unique_vector_division_lift F p onto n hn 0 y.val
      (by rw [y.property, map_zero])
    exact ⟨⟨x, ht⟩, Subtype.ext hx⟩

noncomputable def fullTorsionLabels (F : Type*) [Field F] [CharZero F]
    {V G K B S T : Type*} [AddCommGroup V] [AddCommGroup G]
    [AddCommGroup K] [AddCommGroup B]
    (p : V →+ G) (onto : Function.Surjective p) [Module F p.ker]
    (n : ℕ) (hn : 0 < n) (ι : K →+ G) (π : G →+ B)
    (inj : Function.Injective ι)
    (exactness : ∀ g : G, π g = 0 ↔ ∃ k : K, ι k = g)
    (s : localTorsion n B →+ G) (split : ∀ b, π (s b) = b.val)
    (kernelLabel : {x : K // n • x = 0} ≃ S)
    (baseLabel : {x : B // n • x = 0} ≃ T) :
    {x : V // n • x = 0} ≃ S × T := by
  refine (vectorTorsionEquiv F p onto n hn).trans ?_
  refine (localTorsionSectionEquiv n ι π inj exactness s split).toEquiv.symm.trans ?_
  exact Equiv.prodCongr kernelLabel baseLabel

end Q484.JointCrystal
