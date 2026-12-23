import Q484.Spectral.LatticeProfileTensor
import Q484.Spectral.SweepExpansion
namespace Q484.Spectral
open Finset
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 2000000

theorem n50_expand {r R n m : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
    (e : Fin m ≃ (Fin r → Fin R) × Fin (R^3)) (Y E : CellArray c ℝ)
    (l : ℝ) (w : latticeDraw c seq)
    (x : latticeOutputs (chamberPorts P c)) (y : latticeInputs (chamberPorts P c)) :
    let coeff := fun i => (latticeSignedCoeff
      (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
      (latticeSignBits c seq w) x y i : ℝ)
    let a := latticeSample (K := ℝ) c e E
    let b := latticeSample (K := ℝ) c e Y
    let term := fun i (A : Finset (Fin m)) =>
      (∏ j ∈ A, a i j) * ∏ j ∈ Aᶜ, (b i j - a i j)
    (∑ i, coeff i * ∏ j, b i j) =
      (∑ i, coeff i * ∑ A ∈ masks m l, term i A) +
      (∑ i, coeff i * ∑ A ∈ (univ : Finset (Fin m)).powerset.filter
        (fun A => l * m < (A.card : ℝ)), term i A) := by
  intro coeff a b term
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_add]
  apply congrArg (fun z => coeff i * z)
  have h : (∏ j, b i j) = ∏ j, (a i j + (b i j - a i j)) := by
    simp
  rw [h,prod_add,← sum_filter_add_sum_filter_not _ (fun A => (A.card : ℝ) ≤ l * m)]
  have comp (A : Finset (Fin m)) : univ \ A = Aᶜ := by ext; simp
  simp only [masks,term,comp,not_le]
end Q484.Spectral
