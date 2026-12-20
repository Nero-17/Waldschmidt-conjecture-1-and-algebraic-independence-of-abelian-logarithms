import Mathlib
namespace Q484.HeightFull
variable {H A C : Type} [AddCommGroup H] [AddCommGroup A] [AddCommGroup C]

theorem markedRawAvoid {S : ℂ → ℂ} (q : A) (φ : H →+ A) (bad : Set H)
    (ι : A →+ C) (proj : ℂ →+ C) (log : A → ℂ)
    (lift : ∀ a, proj (log a) = ι a)
    (nz : ∀ a z, proj z = ι a → a ≠ 0 → S z ≠ 0)
    (hq : q ≠ 0) (avoid : ∀ a, a ∉ bad → φ a ≠ 0 ∧ φ a ≠ -q) :
    (∀ a, a ∉ bad → S (log (φ a)) ≠ 0 ∧ S (log (φ a) + log q) ≠ 0) ∧
    S (log q) ≠ 0 ∧
    (∀ a b, a+b ∉ bad → S (log (φ a)+log (φ b)) ≠ 0 ∧
      S (log (φ a)+log (φ b)+log q) ≠ 0) := by
  have pair (a : H) (ha : a ∉ bad) (z : ℂ) (e : proj z = ι (φ a)) :
      S z ≠ 0 ∧ S (z+log q) ≠ 0 := by
    obtain ⟨h₁,h₂⟩ := avoid a ha
    exact ⟨nz _ _ e h₁,nz (φ a+q) _ (by rw [map_add,e,lift,map_add])
      (fun h => h₂ (eq_neg_of_add_eq_zero_left h))⟩
  refine ⟨fun a ha => pair a ha _ (lift _),nz q _ (lift q) hq,?_⟩
  intro a b hab
  apply pair (a+b) hab
  rw [map_add,lift,lift,map_add φ,map_add ι]

theorem markedRawAvoid_bad (q : A) (φ : H →+ A) (bad : Set H)
    (inj : Function.Injective φ) (b : H) (hb : φ b = q)
    (zero : 0 ∈ bad) (neg : -b ∈ bad) :
    ∀ a, a ∉ bad → φ a ≠ 0 ∧ φ a ≠ -q := by
  intro a ha
  constructor
  · intro e
    exact ha ((inj (e.trans (map_zero φ).symm)).symm ▸ zero)
  · intro e
    have h : a = -b := inj (by rw [map_neg,hb,e])
    exact ha (h.symm ▸ neg)

#print axioms markedRawAvoid
#print axioms markedRawAvoid_bad
end Q484.HeightFull
