import Q484.Curve.ComplexPadicDense

namespace Q484.Crystal
open Cardinal

theorem descend72CardUpper34 (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
    [Countable F] (p : ℕ) [Fact p.Prime] [Algebra F ℂ_[p]] :
    #(ℂ_[p]) ≤ Cardinal.continuum := by
  let ι := algebraMap F ℂ_[p]
  have hd : DenseRange ι := Q484.Curve.complexPadicDense F p
  let code (x : ℂ_[p]) : Set (F × ℚ) := {a | dist x (ι a.1) < (a.2 : ℝ)}
  have inj : Function.Injective code := by
    intro x y h
    by_contra ne
    have pos := dist_pos.mpr ne
    obtain ⟨_,⟨a,rfl⟩,ha⟩ :=
      Metric.mem_closure_iff.mp (hd x) (dist x y / 3) (by positivity)
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show dist x (ι a) < dist x y / 2 by linarith)
    have hx : (a,q) ∈ code x := hq
    rw [h] at hx
    change dist y (ι a) < (q : ℝ) at hx
    have tri := dist_triangle x (ι a) y
    rw [dist_comm (ι a) y] at tri
    linarith
  refine (Cardinal.mk_le_of_injective inj).trans ?_
  rw [Cardinal.mk_set]
  exact Cardinal.power_le_power_left (by norm_num) (Cardinal.mk_le_aleph0 (α := F × ℚ))

#print axioms descend72CardUpper34
end Q484.Crystal
