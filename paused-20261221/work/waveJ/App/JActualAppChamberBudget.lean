import JActualAppChamber
import JActualAppGather

namespace Q484.Spectral
open Real
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

theorem actualChamberBudget29 {r R : ℕ} [Nontrivial (Fin r)]
    {J : Type} [Fintype J] {P : J → FixedPorts r R} {g : Fin r → ℝ}
    (hR : 0 < R) (T : ImageTarget) (hn : T.ordinary) (x : ↥(latticeLocations P) → T.Y)
    (c : PortChoice P g) (E Z G : CellArray c ℝ) (l u : ℝ) (y : (Fin r → Fin R) → T.Y) :
    ∃ (H : OrdinarySystem ↥(latticeLocations P)) (a : ℝ)
      (Q : (Fin r → Fin R) → OrdinarySystem (Fin r)) (t : (Fin r → Fin R) → ℝ),
      0 ≤ a ∧ (∀ o, 0 ≤ t o) ∧
      (∀ o, t o ≤ (∑ i, T.dist (y o) (x (latticeLocation P o i))) * R) ∧
      (∀ o (D : Fin r → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
        T.cost (Fin r) (x ∘ latticeLocation P o) D V =
          t o * (log ((Q o).value D V) / log 2) / R) ∧
      ∀ (p : GridProfile r R l u) (o : Fin r → Fin R), latticeCellBlock c E Z G l u p o ≠ 0 →
        a * (log (H.placed (latticeLocation P o) (latticeBlockAlphabet P)
          (latticeCellBlock c E Z G l u p o)) / log 2) ≤
        sweepCellValue p Q (latticeSiteAlphabet P) (latticeCellFamily c E Z G) t o / R := by
  obtain ⟨H,a,Q,t,ha,ht,price,block⟩ := actualChamberRescale29 hR T hn x c E Z G l u
  refine ⟨H,a,Q,t,ha,ht,?_,price,block⟩
  intro o
  exact chamberGather29 hR T hn (x ∘ latticeLocation P o) (y o) (Q o) (t o) (price o)

#print axioms actualChamberBudget29
end Q484.Spectral
