import Q484.HeightFull.MarkedUnitSlopeReal
import Q484.HeightFull.MarkedUnitTripleChoice

namespace Q484.HeightFull
open Q484.HeightGrid Q484.Height.MarkedUnit
open scoped Classical
variable {F C : Type} [Field F] [CharZero F] [AddCommGroup C] {g₂ g₃ : F}

theorem markedSlopeAll (σ : F →+* ℂ) {S A X Y ζ : ℂ → ℂ}
    (d : SlopeDisc S A X Y ζ ⊤) (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (ι : (markedShort g₂ g₃).Point →+ C) (proj : ℂ →+ C)
    (nz : ∀ a z, proj z = ι a → a ≠ 0 → S z ≠ 0)
    (hp : ∀ a z, proj z = ι a → a ≠ 0 → σ (markedX a) = X z)
    (hy : ∀ a z, proj z = ι a → a ≠ 0 → σ (markedY a) = Y z)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - σ g₂ / 2) :
    ∀ a b, validPair {0} a b → ∀ r s, proj r = ι a → proj s = ι b →
      σ (markedM a b) = ζ (r+s) - ζ r - ζ s := by
  intro a b h r s hr hs
  simp only [validPair,Finset.mem_singleton] at h
  have e : proj (r+s) = ι (a+b) := by rw [map_add,hr,hs,map_add]
  exact markedSlopeReal σ d simple a b h.1 h.2.1 h.2.2 r s
    (nz a r hr h.1) (nz b s hs h.2.1) (nz _ _ e h.2.2)
    (hp a r hr h.1) (hy a r hr h.1) (hp b s hs h.2.1) (hy b s hs h.2.1)
    (ode s (nz b s hs h.2.1))

#print axioms markedSlopeAll
end Q484.HeightFull
