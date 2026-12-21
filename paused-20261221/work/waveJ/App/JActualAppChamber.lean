import Q484.Spectral.LatticeBlockRescale
import Q484.Spectral.LatticeLocationsNontrivial
import Q484.Spectral.ImageTarget

namespace Q484.Spectral
open Real
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

theorem actualChamberRescale29 {r R : ℕ} [Nontrivial (Fin r)]
    {J : Type} [Fintype J] {P : J → FixedPorts r R} {g : Fin r → ℝ}
    (hR : 0 < R) (T : ImageTarget) (hn : T.ordinary) (x : ↥(latticeLocations P) → T.Y)
    (c : PortChoice P g) (E Z G : CellArray c ℝ) (l u : ℝ) :
    ∃ (H : OrdinarySystem ↥(latticeLocations P)) (a : ℝ)
      (Q : (Fin r → Fin R) → OrdinarySystem (Fin r)) (t : (Fin r → Fin R) → ℝ),
      0 ≤ a ∧ (∀ o, 0 ≤ t o) ∧
      (∀ o (D : Fin r → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
        T.cost (Fin r) (x ∘ latticeLocation P o) D V =
          t o * (log ((Q o).value D V) / log 2) / R) ∧
      ∀ (p : GridProfile r R l u) (o : Fin r → Fin R), latticeCellBlock c E Z G l u p o ≠ 0 →
        a * (log (H.placed (latticeLocation P o) (latticeBlockAlphabet P)
          (latticeCellBlock c E Z G l u p o)) / log 2) ≤
        sweepCellValue p Q (latticeSiteAlphabet P) (latticeCellFamily c E Z G) t o / R := by
  haveI : Nontrivial ↥(latticeLocations P) := latticeLocations_nontrivial P hR
  obtain ⟨H,a,ha,_,hplaced⟩ := hn.normal _ x
  have hlocal := fun o : Fin r → Fin R => hn.normal (Fin r) (x ∘ latticeLocation P o)
  choose Q t₀ hlocal' using hlocal
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  let t := fun o => (R : ℝ) * t₀ o
  have price : ∀ o (D : Fin r → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
      T.cost (Fin r) (x ∘ latticeLocation P o) D V =
        t o * (log ((Q o).value D V) / log 2) / R := by
    intro o D _ V hV
    rw [(hlocal' o).2.1 D V hV]
    dsimp [t]
    rw [mul_assoc, mul_div_cancel_left₀ _ hR'.ne']
  refine ⟨H,a,Q,t,ha,fun o => mul_nonneg hR'.le (hlocal' o).1,price,?_⟩
  intro p o ho
  refine latticeBlockRescale c E Z G l u p H Q t (a := a) ?_ o ho
  intro z B hB
  exact (hplaced (Fin r) (latticeLocation P z) (latticeBlockAlphabet P) B hB).symm.le.trans
    (price z (latticeBlockAlphabet P) B hB).le

#print axioms actualChamberRescale29
end Q484.Spectral
