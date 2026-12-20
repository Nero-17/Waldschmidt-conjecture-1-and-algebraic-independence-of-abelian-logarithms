import Q484.HeightFull.MarkedUnitPairClear

namespace Q484.Height.MarkedUnit
variable {G L : Type} [AddCommGroup G] [NormedField L]

theorem pairLast (q : G) (t : Fin 3 → G) (X : G → L) (R R' : ℝ) (u v : G)
    (even : ∀ z, X (-z) = X z) (le : R ≤ R')
    (fixed : ∀ w ∈ slopeWindow q t, w ≠ 0 → ‖X w‖ ≤ R)
    (hu : clears ↑(slopeWindow q t) (fun z => z = 0 ∨ R < ‖X z‖) u)
    (hv : clears ↑(slopeWindow q t) (fun z => z = 0 ∨ R < ‖X z‖) v)
    (hw : u+v ≠ 0) (hp : u+v ≠ q) (hm : u+v ≠ -q)
    (last : windowAt q t X R' (u+v)) :
    pairWindow q t X R' u v ∧ u ≠ 0 ∧ v ≠ 0 ∧ u+v ≠ 0 ∧
    u+v+q ≠ 0 ∧ u+v-q ≠ 0 ∧ u+q ≠ 0 ∧ u-q ≠ 0 ∧ v+q ≠ 0 ∧ v-q ≠ 0 := by
  classical
  have aux (z : G) (h : clears ↑(slopeWindow q t) (fun z => z = 0 ∨ R < ‖X z‖) z) :
      windowAt q t X R' z ∧ z ≠ 0 ∧ z+q ≠ 0 ∧ z-q ≠ 0 := by
    have ne (w : G) (hm : w ∈ slopeWindow q t) : z+w ≠ 0 :=
      fun e => h w hm (Or.inl e)
    refine ⟨?_,by simpa using ne 0 (by simp [slopeWindow]),ne q (by simp [slopeWindow]),
      by rw [sub_eq_add_neg]; exact ne (-q) (by simp [slopeWindow])⟩
    intro w hw _
    rw [even]
    exact and_self_iff.mpr ((le_of_not_gt (fun e => h w hw (Or.inr e))).trans le)
  obtain ⟨a,a₀,a₁,a₂⟩ := aux _ hu
  obtain ⟨b,b₀,b₁,b₂⟩ := aux _ hv
  refine ⟨?_,a₀,b₀,hw,fun e => hm (eq_neg_of_add_eq_zero_left e),
    sub_ne_zero.mpr hp,a₁,a₂,b₁,b₂⟩
  rintro z (rfl|rfl|rfl|rfl)
  · intro w hw hn
    rw [even,zero_add]
    exact and_self_iff.mpr ((fixed w hw (by simpa using hn)).trans le)
  · exact a
  · exact b
  · exact last

#print axioms pairLast
end Q484.Height.MarkedUnit
