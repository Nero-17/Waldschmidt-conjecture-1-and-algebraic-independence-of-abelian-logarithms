import Q484.Readout.GridComplete
import Q484.Smooth.MultiJet

namespace Q484.ChartPhysical
open Q484.Readout Q484.Smooth
open scoped Classical Fin.CommRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n N l order : ℕ} [NeZero N] {F : Type} [Field F] {c c₀ bad : ℕ}
local notation "Y" => JetIndex l order × Multiplicative (FullGrid (Fin n) N)

/-- Transfer the three estimates to the equality test used by AppliedGrid. -/
theorem discRanksWith (eq target : DecidableEq Y) (R : ℝ)
    (corr lift : Matrix Y Y F)
    (hl : letI := eq
          lift.rank ≤ bad + (1-corr).rank)
    (hc : letI := eq
          (1-corr).rank * ⌊R^31⌋₊ ≤ 2*c*Fintype.card Y)
    (hb : bad * ⌊R^31⌋₊ ≤ Fintype.card Y*(1+c₀)) :
    letI := target
    lift.rank ≤ bad + (1-corr).rank ∧
    (1-corr).rank * ⌊R^31⌋₊ ≤ 2*c*Fintype.card Y ∧
    bad * ⌊R^31⌋₊ ≤ Fintype.card Y*(1+c₀) := by
  have he : eq = target := Subsingleton.elim _ _
  cases he
  exact ⟨hl,hc,hb⟩

end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.discRanksWith
