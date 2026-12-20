import Q484.HeightFull.RankMilneMultiplier

namespace Q484.HeightFull

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (π : ℂ →+ H) (ι : G →+ H) (sur : Function.Surjective π) (inj : Function.Injective ι)

theorem rankMilneMultiplierConj (c : AddMonoid.End G)
    (hc : ∀ z x, π z = ι x → π (star z) = ι (c x)) :
    ∀ a b : rankMilneMultiplier π ι, (b : ℂ) = star (a : ℂ) →
      ∀ y, c (rankMilneRep π ι sur inj a y) = rankMilneRep π ι sur inj b (c y) := by
  intro a b hab y
  obtain ⟨z,hz⟩ := sur (ι y)
  apply inj
  rw [← hc _ _ (rankMilneRep_apply π ι sur inj a z y hz),
    ← rankMilneRep_apply π ι sur inj b _ _ (hc z y hz), hab, star_mul, mul_comm]

theorem rankMilneMultiplierLift (f : AddMonoid.End G) (a : ℂ)
    (hf : ∀ z x, π z = ι x → π (a*z) = ι (f x)) :
    ∃ r : rankMilneMultiplier π ι, ∀ x, f x = rankMilneRep π ι sur inj r x := by
  let r : rankMilneMultiplier π ι := ⟨a, f, hf⟩
  exact ⟨r, DFunLike.congr_fun (rankMilneRep_eq π ι sur inj r f hf).symm⟩

#print axioms rankMilneMultiplierConj
#print axioms rankMilneMultiplierLift
end Q484.HeightFull
