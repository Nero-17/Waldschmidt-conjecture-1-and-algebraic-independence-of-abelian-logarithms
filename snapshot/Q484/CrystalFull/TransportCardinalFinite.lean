import Mathlib

namespace Q484.CrystalFull
open Cardinal Filter Topology

theorem transportCardinalFinite (p : ℕ) [Fact p.Prime] (F : Type)
    [NormedField F] [NormedAlgebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] :
    Cardinal.mk F ≤ Cardinal.continuum := by
  have approx (x : ℚ_[p]) : ∃ a : ℕ → ℚ, Tendsto (fun n => (a n : ℚ_[p])) atTop (𝓝 x) := by
    obtain ⟨b,hb,lim⟩ := mem_closure_iff_seq_limit.mp (Padic.denseRange_ratCast p x)
    choose a ha using hb
    exact ⟨a,by simpa only [ha] using lim⟩
  choose a ha using approx
  let e := (Module.finBasis ℚ_[p] F).equivFun
  let code (x : F) (u : Fin (Module.finrank ℚ_[p] F) × ℕ) := a (e x u.1) u.2
  have inj : Function.Injective code := by
    intro x y h
    apply e.injective
    funext i
    have eq : a (e x i) = a (e y i) := funext fun n => congrFun h (i,n)
    have hx := ha (e x i)
    rw [eq] at hx
    exact tendsto_nhds_unique hx (ha (e y i))
  refine (Cardinal.mk_le_of_injective inj).trans ?_
  rw [← power_def, Cardinal.mkRat, ← aleph0_power_aleph0]
  exact power_le_power_left aleph0_ne_zero mk_le_aleph0

#print axioms transportCardinalFinite
end Q484.CrystalFull
