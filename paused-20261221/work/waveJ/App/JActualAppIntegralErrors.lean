import JActualAppDrawTail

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
set_option maxHeartbeats 2200000 in
theorem commonDrawIntegral29 (b q : ℕ) (ε l u : ℝ)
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
        (∀ (ord : ∀ v v', SweepEdge c v v' → seq.symm v < seq.symm v')
          (x : latticeOutputs (chamberPorts P c)) (y : latticeInputs (chamberPorts P c)),
            (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (R*N)) => l * (R*N : ℕ) < (s.card : ℝ)),
              latticeSweepValue c seq ord (latticeBoxEquiv R r) (fun i j => (E i j : ℂ)) s w x y) =
            ∑ word, ∑ legs, latticeReducedCoeff
              (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
              (latticeSignBits c seq w) x y word legs *
              (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (R*N)) => l * (R*N : ℕ) < (s.card : ℝ)),
                let i := (readFree (chamberPorts P c) legs, word, legs)
                (∏ j ∈ s, (latticeSample (K := ℝ) c (latticeBoxEquiv R r) E i j : ℂ)) *
                  ∏ j ∈ sᶜ, ((latticeSample (K := ℝ) c (latticeBoxEquiv R r) Z i j : ℂ) + (latticeSample (K := ℝ) c (latticeBoxEquiv R r) G i j : ℂ)))) ∧
        ∃ big z : latticeOutputs (chamberPorts P c) → latticeInputs (chamberPorts P c) → ℤ,
          ∀ x y,
          (2 : ℤ) ^ ⌈rate * N⌉₊ ∣ big x y ∧
          |z x y| ≤ ⌊(2 : ℝ)^(-(rate * N)) * (2 : ℝ)^(b * (R * N))⌋ ∧
          latticeRawContraction (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
            (latticeSignBits c seq w) y x =
            ((V x y + (big x y : ℝ) + (z x y : ℝ) / 2 ^ (b * (R*N)) : ℝ) : ℂ) ∧
          |(z x y : ℝ) / 2 ^ (b * (R*N))| ≤ (2 : ℝ)^(-(rate * N)) := by
  intro N rate
  obtain ⟨seq,ord,w,hn,ht,hmesh,htail,p,z,herror⟩ :=
    commonDrawWithTail29 c E Z G split b q ε l u he hq hu hl hZ hG
  refine ⟨seq,ord,w,hn,ht,hmesh,htail,fun x y => (2 : ℤ)^⌈rate * N⌉₊ * p x y,z,?_⟩
  intro x y
  obtain ⟨heq,hsmall⟩ := herror x y
  refine ⟨⟨p x y,rfl⟩,?_,?_,hsmall⟩
  · have hd : 0 < (2 : ℝ)^(b * (R*N)) := by positivity
    rw [abs_div, abs_of_pos hd] at hsmall
    apply Int.le_floor.mpr
    rw [Int.cast_abs]
    exact (div_le_iff₀ hd).mp hsmall
  · simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using heq

#print axioms commonDrawIntegral29
end
end Q484.Spectral
