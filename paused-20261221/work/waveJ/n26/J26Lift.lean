import Q484.CrystalFull.LiftFinal

namespace Q484.CrystalFull

variable {E D Y : Type*} [AddCommGroup E] [AddCommGroup D] [AddCommGroup Y]
    (r : E →+ D) (f : D ≃+ Y) (a : AddMonoid.End E) (β : AddMonoid.End Y)
    (comm : ∀ x, f (r (a x)) = β (f (r x)))

include comm in
theorem markedLift_orbit_sum {ι : Type*} (s : Finset ι) (x : ι → E)
    (c : ι → ℤ) (n : ι → ℕ) :
    f (r (∑ i ∈ s, c i • (a^[n i]) (x i))) =
      ∑ i ∈ s, c i • (β^[n i]) (f (r (x i))) := by
  have transfer : Function.Semiconj (fun z => f (r z)) a β := comm
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul]
  exact congrArg (fun z : Y => c i • z) (transfer.iterate_right (n i) (x i))

include comm in
theorem markedLift_grid_relations (surj : Function.Surjective r) {ι : Type*} (y : ι → Y) :
    ∃ x : ι → E, (∀ i, f (r (x i)) = y i) ∧
      ∀ (s : Finset ι) (c : ι → ℤ) (n : ι → ℕ),
        (∑ i ∈ s, c i • (a^[n i]) (x i)) ∈ r.ker ↔
          (∑ i ∈ s, c i • (β^[n i]) (y i)) = 0 := by
  choose x hx using fun i => surj (f.symm (y i))
  have mark (i : ι) : f (r (x i)) = y i := (congrArg f (hx i)).trans (f.apply_symm_apply _)
  refine ⟨x, mark, fun s c n => ?_⟩
  rw [AddMonoidHom.mem_ker, ← f.injective.eq_iff, map_zero,
    markedLift_orbit_sum r f a β comm s x c n]
  simp only [mark]

end Q484.CrystalFull
