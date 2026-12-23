import Q484.Spectral.Flux
import Q484.Spectral.SweepChamber
namespace Q484.Spectral

theorem n50_supplied_neighbor {r R : ℕ} {J : Type} {P : J → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (j : J) (copy : Fin (R^3))
    (i : Fin r) (hi : i ∈ (P j).sites) (hne : i ≠ c.star j)
    (o oStar : Fin r → Fin R)
    (same : checkAt i o = checkAt (c.star j) oStar) (origin : ℝ) :
    latticePoint g origin (fun t => (oStar t).val) <
      latticePoint g origin (fun t => (o t).val) ∧
    (j,copy,oStar) ≠ (j,copy,o) := by
  have h := congrArg (latticePoint g origin) same
  rw [latticePoint_checkAt,latticePoint_checkAt] at h
  have lt : latticePoint g origin (fun t => (oStar t).val) <
      latticePoint g origin (fun t => (o t).val) := by
    linarith [c.largest j i hi hne]
  refine ⟨lt,?_⟩
  intro e
  have he : oStar = o := congrArg (fun z : J × Fin (R^3) × (Fin r → Fin R) => z.2.2) e
  subst oStar
  exact (lt_irrefl _) lt

#print axioms n50_supplied_neighbor
end Q484.Spectral
