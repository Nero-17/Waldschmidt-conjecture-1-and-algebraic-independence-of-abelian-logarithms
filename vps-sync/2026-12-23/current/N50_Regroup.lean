import N50_Errors
import Q484.Spectral.LatticeProfileExpand

namespace Q484.Spectral
open Real Finset Filter
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false

theorem n50_same_cutoffs {C I : Type} [Fintype C] [Fintype I]
    (l u : ℝ) (v w : C → I → Fin 3)
    (h : sweepMultiplicity v = sweepMultiplicity w) :
    v ∈ sweepWords l u ↔ w ∈ sweepWords l u := by
  simp only [sweepWords, mem_filter, mem_univ, true_and, h]

theorem n50_regroup {r R n : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
    (ord : ∀ u v, SweepEdge c u v → seq.symm u < seq.symm v)
    (e : Fin (R * R^(r+2)) ≃ (Fin r → Fin R) × Fin (R^3))
    (E Z G : CellArray c ℝ) (b q : ℕ) (ε l u : ℝ) (hR : 0 < R)
    (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))
    (he : Real.sqrt (frobeniusSq (fun x y => (E x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hl : log (1+3*ε) / log 2 < l)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ)) :
    let N := R^(r+2)
    let C := ∑ a, ((P a).sites.card : ℝ) * r * Real.logb 2 (P a).m
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε)) C
    Tendsto rate atTop atTop ∧
    ∃ w : latticeDraw c seq, ∀ x y,
      ((latticeKeptValue c seq e E Z G l u w x y : ℝ) : ℂ) =
        (∑ t : GridProfile r R l u, ∑ i : latticeFillings (chamberPorts P c),
          (latticeSignedCoeff (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
            (latticeSignBits c seq w) x y i : ℂ) *
          ∏ o, latticeProfileCell c E Z G l u t i o) ∧
      ∃ p z : ℤ,
      latticeRawContraction (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
        (latticeSignBits c seq w) y x =
        ((latticeKeptValue c seq e E Z G l u w x y +
          2 ^ ⌈(u*q-(1-u)*b) * ((R*N : ℕ) : ℝ)⌉₊ * (p : ℝ) +
          (z : ℝ) / 2 ^ (b * (R*N)) : ℝ) : ℂ) ∧
      |(z : ℝ) / 2 ^ (b * (R*N))| ≤ (2 : ℝ)^(-(rate R) * N) := by
  intro N C rate
  obtain ⟨ht,w,hw⟩ := n50_errors c seq ord e E Z G b q ε l u hR split he hq hu hl hZ hG
  refine ⟨ht,w,fun x y => ⟨?_,hw x y⟩⟩
  rw [← latticeProfileTensor_sum c seq e E Z G l u w x y]
  exact Finset.sum_congr rfl fun t _ => latticeProfileExpand c seq e E Z G l u w t x y

#print axioms n50_same_cutoffs
#print axioms n50_regroup
end Q484.Spectral
