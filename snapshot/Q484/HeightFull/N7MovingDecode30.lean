import Q484.HeightFull.N7PairMoving29
import Q484.HeightFull.N7SampleOrbitDecode

namespace Q484.HeightFull
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.JointCrystal Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

theorem n7MovingDecode30 {I E B : Type} [LinearOrder I] [Fintype I]
    [AddCommGroup E] [AddCommGroup B] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ SingleCol I (PairIndex I)) (P Q : E) (hQ : N • Q = P)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β : killedBy N B ≃+ ZMod N × ZMod N) (base : I → E →+ B)
    (proj : ∀ z : killedBy N E, ∀ i, base i z.val = (β.symm ((basis z).1 i)).val)
    {K : I → Type} [∀ i, Fintype (K i)] (mark : ∀ i, K i → B) (R : ℝ)
    (budget : (Fintype.card I + 2 + 2 * ∑ i, Fintype.card (K i)) *
      (Fintype.card (Multiplicative (Fin d → ZMod N)) / N^2) * ⌊R⌋₊^40 ≤
        Fintype.card (Multiplicative (Fin d → ZMod N))) :
    ∃ except : Finset (Multiplicative (Fin d → ZMod N)),
      except.card ≤ (Fintype.card I + 2 + 2 * ∑ i, Fintype.card (K i)) *
        (Fintype.card (Multiplicative (Fin d → ZMod N)) / N^2) ∧
      except.card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
      ∀ y, y ∉ except →
        let dec := curveModelDecode N P Q hQ basis β β (y.toAdd ∘ e.symm ∘ collapseCol)
        (∀ i, base i (curveModelMarked N P dec.1) ≠ 0 ∧
          ∀ k, base i (curveModelMarked N P dec.1) ≠ mark i k ∧
            base i (curveModelMarked N P dec.1) ≠ -mark i k) ∧
        (∀ j, (dec.2.1 j).val ≠ 0) ∧ (∀ j, (dec.2.2 j).val ≠ 0) := by
  obtain ⟨exc, count, price, avoid⟩ :=
    n7PairMoving29 e β (fun i => base i Q) mark R budget
  refine ⟨exc, count, price, ?_⟩
  intro y hy dec
  obtain ⟨hm, hn⟩ := avoid y hy
  obtain ⟨h, h₀, h₁⟩ := n7SampleOrbitDecode e P Q hQ basis β base proj y.toAdd
  change (∀ i, base i (curveModelMarked N P dec.1) = _) at h
  change (∀ j, dec.2.1 j = _) at h₀
  change (∀ j, dec.2.2 j = _) at h₁
  have nz (j : Fin 2) : (β.symm (rank61SingleSamplePair e (.inr j) y.toAdd)).val ≠ 0 := by
    intro hz
    apply hn j
    apply β.symm.injective
    rw [map_zero]
    exact Subtype.ext hz
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [h i]
    exact hm i
  · intro j
    rw [h₀ j]
    exact nz j
  · intro j
    rw [h₁ j]
    exact nz j

#print axioms n7MovingDecode30
end Q484.HeightFull
