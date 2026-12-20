import Mathlib

namespace Q484.HeightFull
variable {G : Type*} [AddCommGroup G] (Λ : AddSubgroup ℂ) (T : G → ℂ)
    (s : ℂ → G) (ζ : ℂ → ℂ)

noncomputable def vectorChordError (z w : ℂ) : ℂ :=
  T (s z + s w - s (z+w)) + ζ (z+w) - ζ z - ζ w

theorem vectorChordSym (z w : ℂ) (_ : z ∉ Λ) (_ : w ∉ Λ) (_ : z+w ∉ Λ) :
    vectorChordError T s ζ z w = vectorChordError T s ζ w z := by
  unfold vectorChordError
  rw [add_comm z w,add_comm (s z) (s w)]
  ring

theorem vectorChordOdd (hs : ∀ z ∉ Λ, s (-z) = -s z)
    (hζ : ∀ z ∉ Λ, ζ (-z) = -ζ z)
    (ht : ∀ z w, z ∉ Λ → w ∉ Λ → z+w ∉ Λ →
      T (-(s z + s w - s (z+w))) = -T (s z + s w - s (z+w)))
    (z w : ℂ) (hz : z ∉ Λ) (hw : w ∉ Λ) (ha : z+w ∉ Λ) :
    vectorChordError T s ζ (-z) (-w) = -vectorChordError T s ζ z w := by
  unfold vectorChordError
  rw [show -z + -w = -(z+w) by abel,hs z hz,hs w hw,hs _ ha,hζ z hz,hζ w hw,hζ _ ha,
    show -s z + -s w - -s (z+w) = -(s z + s w - s (z+w)) by abel,ht z w hz hw ha]
  ring

theorem vectorChordPeriod (η : ℂ → ℂ)
    (hs : ∀ a ∈ Λ, ∀ z ∉ Λ, s (z+a) = s z)
    (hζ : ∀ a ∈ Λ, ∀ z ∉ Λ, ζ (z+a) = ζ z + η a)
    (w a : ℂ) (ha : a ∈ Λ) (z : ℂ) (hz : z ∉ Λ) (hw : z+w ∉ Λ) :
    vectorChordError T s ζ (z+a) w = vectorChordError T s ζ z w := by
  unfold vectorChordError
  rw [add_right_comm z a w,hs a ha _ hz,hs a ha _ hw,hζ a ha _ hz,hζ a ha _ hw]
  ring

#print axioms vectorChordSym
#print axioms vectorChordOdd
#print axioms vectorChordPeriod
end Q484.HeightFull
