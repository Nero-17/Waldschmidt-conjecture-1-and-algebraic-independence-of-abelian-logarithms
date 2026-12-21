import Q484.Spectral.LatticeIdentity
namespace Q484.Spectral
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

theorem maskFreeContraction {r R n : ℕ} {g : Fin r → ℝ} {J : Type} [Fintype J]
    (D : J → LatticePorts r R g) {L : Type} [Fintype L]
    (sign : latticeInputs D → latticeWords D → latticeLegs D → L → Bool)
    (output : latticeOutputs D) (input : latticeInputs D)
    (masks : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℂ)
    (F : Finset (Fin n) → latticeFillings D → ℂ) :
    (∑ m ∈ masks, w m * ∑ i, (latticeSignedCoeff D sign output input i : ℂ) * F m i) =
    ∑ word, ∑ legs, latticeReducedCoeff D sign output input word legs *
      (∑ m ∈ masks, w m * F m (readFree D legs,word,legs)) := by
  rw [← latticeSignedFreeSum D sign output input (fun i => ∑ m ∈ masks, w m * F m i)]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => mul_left_comm _ _ _

set_option maxHeartbeats 1400000 in
theorem actualSweepTail29 {r R n N : ℕ} {A : Type} [Fintype A] {P : A → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
    (ord : ∀ u v, SweepEdge c u v → seq.symm u < seq.symm v)
    (e : Fin (R*N) ≃ (Fin r → Fin R) × Fin (R^3))
    (E Z G : CellArray c ℝ)
    (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))
    (l : ℝ) (w : latticeDraw c seq) (x : latticeOutputs (chamberPorts P c))
    (y : latticeInputs (chamberPorts P c)) :
    (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (R*N)) => l * (R*N : ℕ) < (s.card : ℝ)),
      latticeSweepValue c seq ord e (fun i j => (E i j : ℂ)) s w x y) =
    ∑ word, ∑ legs, latticeReducedCoeff
      (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
      (latticeSignBits c seq w) x y word legs *
      (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (R*N)) => l * (R*N : ℕ) < (s.card : ℝ)),
        let i := (readFree (chamberPorts P c) legs, word, legs)
        (∏ j ∈ s, (latticeSample (K := ℝ) c e E i j : ℂ)) *
          ∏ j ∈ sᶜ, ((latticeSample (K := ℝ) c e Z i j : ℂ) + (latticeSample (K := ℝ) c e G i j : ℂ))) := by
  simp_rw [latticeIdentity c seq ord e E Z G split, latticeMaskedSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun word _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun legs _ => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

#print axioms actualSweepTail29
end Q484.Spectral
