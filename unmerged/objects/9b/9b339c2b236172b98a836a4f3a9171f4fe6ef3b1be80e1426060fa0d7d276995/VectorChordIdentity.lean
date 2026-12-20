import Q484.HeightFull.VectorUniformChart

namespace Q484.Height.MarkedProjection
open Q484.HeightGrid

theorem vectorChordIdentity {A G : Type} [AddCommGroup A] [AddCommGroup G]
    {S X Y ζ g : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ η) (d : SlopeDisc S g X Y ζ ⊤)
    (u : ℂ →+ A) (zeroes : ∀ z, S z = 0 ↔ u z = 0)
    (s : A → G) (i : ℂ →+ G) (T : G → ℂ)
    (readback : ∀ z w, u z ≠ 0 → u w ≠ 0 → u (z+w) ≠ 0 →
      i (T (s (u z) + s (u w) - s (u (z+w)))) = s (u z) + s (u w) - s (u (z+w)))
    (vanish : ∀ z w, u z ≠ 0 → u w ≠ 0 → u (z+w) ≠ 0 →
      T (s (u z) + s (u w) - s (u (z+w))) + ζ (z+w) - ζ z - ζ w = 0) :
    ∀ z w, u z ≠ 0 → u w ≠ 0 → u (z+w) ≠ 0 →
      s (u z) + s (u w) = s (u (z+w)) - i (coverSlope X Y z w) := by
  intro z w hz hw ha
  have eq : T (s (u z) + s (u w) - s (u (z+w))) = -coverSlope X Y z w := by
    rw [coverSlope_eq d h.simple z w (mt (zeroes z).mp hz)
      (mt (zeroes w).mp hw) (mt (zeroes _).mp ha)]
    linear_combination vanish z w hz hw ha
  have r := readback z w hz hw ha
  rw [eq,map_neg] at r
  exact (sub_eq_iff_eq_add.mp r.symm).trans (by rw [add_comm, sub_eq_add_neg])

#print axioms vectorChordIdentity
end Q484.Height.MarkedProjection
