import Q484.HeightFull.MarkedUnitFiniteWindows
import Q484.HeightFull.MarkedUnitWindows

namespace Q484.Height.MarkedUnit
variable {G L : Type} [AddCommGroup G] [NormedField L]

theorem slopeWindow_neg (q : G) (t : Fin 3 → G) :
    ∀ x ∈ slopeWindow q t, -x ∈ slopeWindow q t := by
  classical
  intro x hx
  simp only [slopeWindow,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_biUnion] at hx ⊢
  rcases hx with (rfl|rfl|rfl)|⟨i,hi,h⟩
  · simp
  · simp
  · simp
  · right
    refine ⟨i,hi,?_⟩
    rcases h with rfl|rfl|rfl|rfl <;> simp

theorem pairClear (q : G) (t : Fin 3 → G) (X : G → L) (R : ℝ) (u v : G)
    (even : ∀ z, X (-z) = X z)
    (fixed : ∀ w ∈ slopeWindow q t, w ≠ 0 → ‖X w‖ ≤ R)
    (hu : clears ↑(slopeWindow q t) (fun z => z = 0 ∨ R < ‖X z‖) u)
    (hv : clears ↑(slopeWindow q t) (fun z => z = 0 ∨ R < ‖X z‖) v)
    (hw : clears ↑(slopeWindow q t) (fun z => z = 0 ∨ R < ‖X z‖) (u+v)) :
    pairWindow q t X R u v ∧ u ≠ 0 ∧ v ≠ 0 ∧ u+v ≠ 0 ∧
    u+v+q ≠ 0 ∧ u+v-q ≠ 0 ∧ u+q ≠ 0 ∧ u-q ≠ 0 ∧ v+q ≠ 0 ∧ v-q ≠ 0 := by
  classical
  have aux (z : G) (h : clears ↑(slopeWindow q t) (fun z => z = 0 ∨ R < ‖X z‖) z) :
      windowAt q t X R z ∧ z ≠ 0 ∧ z+q ≠ 0 ∧ z-q ≠ 0 := by
    have ne (w : G) (hm : w ∈ slopeWindow q t) : z+w ≠ 0 :=
      fun e => h w hm (Or.inl e)
    refine ⟨?_,by simpa using ne 0 (by simp [slopeWindow]),ne q (by simp [slopeWindow]),
      by rw [sub_eq_add_neg]; exact ne (-q) (by simp [slopeWindow])⟩
    intro w hm _
    rw [even]
    exact and_self_iff.mpr (le_of_not_gt (fun e => h w hm (Or.inr e)))
  obtain ⟨a,a₀,a₁,a₂⟩ := aux _ hu
  obtain ⟨b,b₀,b₁,b₂⟩ := aux _ hv
  obtain ⟨c,c₀,c₁,c₂⟩ := aux _ hw
  refine ⟨?_,a₀,b₀,c₀,c₁,c₂,a₁,a₂,b₁,b₂⟩
  rintro z (rfl|rfl|rfl|rfl)
  · intro w hm hn
    rw [even,zero_add]
    exact and_self_iff.mpr (fixed w hm (by simpa using hn))
  · exact a
  · exact b
  · exact c

#print axioms pairClear
end Q484.Height.MarkedUnit
