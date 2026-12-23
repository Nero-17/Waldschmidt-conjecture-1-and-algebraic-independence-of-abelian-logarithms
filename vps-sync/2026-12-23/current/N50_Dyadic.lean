import Q484.Spectral.LatticeTwoErrors
import Q484.Spectral.SweepRates
import Q484.Spectral.SweepExpansion

namespace Q484.Spectral
open Filter Real Finset
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1800000

theorem n50_dyadic {r R n m : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
    (e : Fin m ≃ (Fin r → Fin R) × Fin (R^3)) (E Z G : CellArray c ℝ)
    (b q : ℕ) (l : ℝ) (w : latticeDraw c seq)
    (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ))
    (x : latticeOutputs (chamberPorts P c)) (y : latticeInputs (chamberPorts P c)) :
    let coeff := latticeSignedCoeff
      (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
      (latticeSignBits c seq w) x y
    ∃ z : ℤ, ((∑ i, (coeff i : ℝ) * sweepETail l
      (latticeSample (K := ℝ) c e E i) (latticeSample (K := ℝ) c e Z i)
      (latticeSample (K := ℝ) c e G i) : ℝ) : ℂ) =
        (((z : ℝ) / 2 ^ (b * m) : ℝ) : ℂ) := by
  intro coeff
  have hE := latticeErrorDigits c b q E Z G split hZ hG
  obtain ⟨z,hz⟩ := (sweep_expansion univ coeff
    (latticeSample (K := ℝ) c e E) (latticeSample (K := ℝ) c e Z)
    (latticeSample (K := ℝ) c e G) l 1 b q (by simp)
    (fun _ _ _ => by unfold latticeSample; exact hE _ _)
    (fun _ _ _ => by unfold latticeSample; exact hZ _ _)
    (fun _ _ _ => by unfold latticeSample; exact hG _ _)).2.2
  exact ⟨z, congrArg Complex.ofReal hz⟩

theorem n50_dyadic_rate (r b : ℕ) :
    Tendsto (fun R : ℕ => (log (2 + ((b * (R * R^(r+2) : ℕ) : ℝ))) / log 2) /
      ((R^(r+2) : ℕ) : ℝ)) atTop (nhds 0) := by
  refine (sweep_denominator_log₂ r b).congr' (Eventually.of_forall fun R => ?_)
  simp only [Nat.cast_mul, Nat.cast_pow, pow_succ' (R : ℝ) (r+2)]
end Q484.Spectral
