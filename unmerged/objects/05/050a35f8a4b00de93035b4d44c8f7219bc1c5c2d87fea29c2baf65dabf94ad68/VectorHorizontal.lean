import Q484.HeightFull.SigmaChordFormula

namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid Filter Topology

variable {T : Type*} [AddCommGroup T] (i : ℂ →+ T)
    (s : ℂ → T) (ζ : ℂ → ℂ)

theorem vectorLiftAdd {S A X Y : ℂ → ℂ} (d : SlopeDisc S A X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (z w : ℂ) (hz : S z ≠ 0) (hw : S w ≠ 0) (hs : S (z+w) ≠ 0)
    (chord : s z + s w = s (z+w) - i (coverSlope X Y z w)) :
    s z - i (ζ z) + (s w - i (ζ w)) = s (z+w) - i (ζ (z+w)) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_add_add_comm, chord, coverSlope_eq d simple z w hz hw hs, map_sub, map_sub]
  abel

theorem vectorHorizontal (b : T → ℂ)

    (lift : ℂ → T) (z x : ℂ)
    (hsec : ∀ᶠ w in 𝓝 z, ∀ c, b (s w + i c) = c)
    (chart : ∀ᶠ w in 𝓝 z, lift w = s w - i (ζ w))
    (dz : HasDerivAt ζ (-x) z) :
    HasDerivAt (fun w => b (lift w)) x z := by
  have eq : (fun w => b (lift w)) =ᶠ[𝓝 z] (fun w => -ζ w) := by
    filter_upwards [chart,hsec] with w hw hs
    rw [hw, sub_eq_add_neg, ← map_neg, hs]
  exact (show HasDerivAt (fun w => -ζ w) x z by simpa only [neg_neg, Pi.neg_def] using dz.neg).congr_of_eventuallyEq eq

#print axioms vectorLiftAdd
#print axioms vectorHorizontal
end Q484.HeightFull


