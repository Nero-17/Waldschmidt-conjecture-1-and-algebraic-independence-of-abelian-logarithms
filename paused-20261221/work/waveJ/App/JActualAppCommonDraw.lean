import Q484.Spectral.LatticeActual
import Q484.Spectral.LatticeMeshProjection
import Q484.Spectral.LatticeApproximant
import Q484.Spectral.LatticeInputSize
import Q484.Spectral.SweepOrder

namespace Q484.Spectral
open Real Finset
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g)
  (E Z G : CellArray c ℝ)
  (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))

include split in
set_option maxHeartbeats 1600000 in
theorem latticeCommonDraw29 (b q : ℕ) (ε l u : ℝ)
    (he : Real.sqrt (frobeniusSq (fun x y => (E x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hl : log (1+3*ε) / log 2 < l)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ)) :
    let N := R^(r+2)
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε))
      (∑ a, ((P a).sites.card : ℝ) * r * (P a).m) R
    ∃ seq : Fin (Fintype.card (SweepNode P)) ≃ SweepNode P,
      (∀ v v', SweepEdge c v v' → seq.symm v < seq.symm v') ∧
      ∃ w : latticeDraw c seq,
        let V := latticeKeptValue c seq (latticeBoxEquiv R r) E Z G l u w
        (0 < rate * N → ∀ y, ∃ x, V x y ≠ 0) ∧
        (∀ b, let t := latticeDrawBoundary c seq w (latticeSignBits c seq w) b; t = 0 ∨ t = 1 ∨ t = -1) ∧
        (∀ (h : Fin r → ℝ) (d : PortChoice P h) (S : Type) [Fintype S]
          (snap : ↥(latticeLocations P) → S),
          Function.Bijective (fun z : {z // latticeMeshExact c seq w
            (latticeSignBits c seq w) snap z ≠ 0} => (latticeMeshEquiv d snap z.val).2)) ∧
        ∃ p z : latticeOutputs (chamberPorts P c) → latticeInputs (chamberPorts P c) → ℤ,
          ∀ x y,
          latticeRawContraction (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
            (latticeSignBits c seq w) y x =
            ((V x y + 2 ^ ⌈rate * N⌉₊ * (p x y : ℝ) + (z x y : ℝ) / 2 ^ (b * (R*N)) : ℝ) : ℂ) ∧
          |(z x y : ℝ) / 2 ^ (b * (R*N))| ≤ (2 : ℝ)^(-(rate * N)) := by
  intro N rate
  obtain ⟨seq,ord,w,hn,hw⟩ := latticeActual c E Z G split b q ε l u he hq hu hl hZ hG
  choose p z hpz using hw
  refine ⟨seq,ord,w,hn,?_,?_,p,z,hpz⟩
  · exact latticeDrawTernary c seq w (latticeSignBits c seq w)
  · intro h d S _ snap
    exact latticeMeshProjection c d seq w (latticeSignBits c seq w) snap

#print axioms latticeCommonDraw29
end
end Q484.Spectral
