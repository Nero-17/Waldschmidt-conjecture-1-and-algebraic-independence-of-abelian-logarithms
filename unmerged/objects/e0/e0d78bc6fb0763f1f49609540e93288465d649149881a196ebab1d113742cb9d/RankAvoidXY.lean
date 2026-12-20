import Q484.HeightComplex.MarkedAbscissa
import Q484.HeightFull.MarkedOrdinateNonzero
namespace Q484.HeightFull
open Filter
open scoped Classical
theorem rankAvoidXY {F I : Type} [Field F] [CharZero F] [Finite I] {g₂ g₃ : F}
    (points : I → (markedShort g₂ g₃).Point) (ind : LinearIndependent ℤ points) :
    ∀ᶠ m : ℕ in atTop, ∀ i, markedX (m • points i) ≠ 0 ∧ markedY (m • points i) ≠ 0 := by
  refine eventually_all.mpr fun i => ?_
  have hp (n : ℕ) (hn : 0 < n) : n • points i ≠ 0 := by
    intro he
    have h := linearIndependent_iff'.mp ind {i} (fun _ => (n : ℤ)) (by simpa using he)
      i (Finset.mem_singleton_self i)
    exact (Nat.ne_of_gt hn) (by exact_mod_cast h)
  filter_upwards [markedX_eventually (points i) hp, eventually_gt_atTop 0] with m hx hm
  refine ⟨hx,(markedOrdinateNonzero _).mp ?_⟩
  rw [← mul_smul]
  exact hp _ (by positivity)
#print axioms rankAvoidXY
end Q484.HeightFull
