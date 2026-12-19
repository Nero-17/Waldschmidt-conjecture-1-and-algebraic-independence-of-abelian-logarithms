import Q484.MixedSlots.ThreeGridZeroOriginalRankN7
import Q484.MixedSlots.ThreeShiftJointBoxN6
namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.Local Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 4000000
variable {d N J : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "I" => JetIndex d J × G
local notation "Y" => JetIndex d J × (Fin d → Fin N)

theorem threeShiftMaskedRank23 (M : Matrix (Fin d) (Fin d) ℂ)
    (S : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (π : Equiv.Perm I)
    (hπ : ∀ i, (π i).1 = i.1 ∧ (π i).2.toAdd = S.val.mulVec i.2.toAdd)
    (A C : Matrix I I ℂ) (hC : C = waveShear π A)
    (trim : Matrix I I ℂ) (bad : Finset G)
    (agree : ∀ y ∉ bad, ∀ i j, A (i,y) j = trim (i,y) j)
    (ℓ R a : ℕ) (ε b : ℝ)
    (count : bad.card * R^31 ≤ a * Fintype.card G)
    (source :
      let basis := signedColumns J (fun x : G => gridPoint (residuePoint x.toAdd))
        (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
      ∃ (inv : Matrix Y I ℂ) (err : Matrix I I ℂ) (B : Matrix Y Y ℂ),
      inv * basis = 1 ∧ inv * (trim - err) * basis = B ∧
      (∀ x y, frequencyBox ℓ R x ≠ frequencyBox ℓ R y → B x y = 0) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ b) :
      let basis := signedColumns J (fun x : G => gridPoint (residuePoint (S.val.mulVec x.toAdd)))
        (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
      ∃ (inv : Matrix Y I ℂ) (err : Matrix I I ℂ) (B Z : Matrix Y Y ℂ),
      inv * basis = 1 ∧ inv * (C - err) * basis = B + Z ∧
      (∀ x y, frequencyBox ℓ R x ≠ frequencyBox ℓ R y → B x y = 0) ∧
      Z.rank * R^31 ≤ a * Fintype.card I ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ b := by
  apply threeShiftJointBoxN6 M S π hπ A C hC ℓ R a ε b
  intro basis
  obtain ⟨inv,err,B,hi,he,hbox,herr,hB⟩ := source
  refine ⟨inv,err,B,inv * (A - trim) * basis,hi,?_,hbox,?_,herr,hB⟩
  · change inv * (trim - err) * basis = B at he
    rw [← he, ← Matrix.add_mul, ← Matrix.mul_add]
    rw [show trim - err + (A - trim) = A - err by abel]
  · have hd : (A - trim).rank ≤ Fintype.card (JetIndex d J) * bad.card := by
      refine (Q484.MovingCompare.rank_rows ((Finset.univ : Finset (JetIndex d J)) ×ˢ bad) _ ?_).trans ?_
      · intro i hi j
        have hy : i.2 ∉ bad := fun h => hi (Finset.mem_product.mpr ⟨Finset.mem_univ _,h⟩)
        rw [Matrix.sub_apply]
        exact sub_eq_zero.mpr (agree i.2 hy i.1 j)
      · rw [Finset.card_product,Finset.card_univ]
    have hr : (inv * (A - trim) * basis).rank ≤ (A - trim).rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    refine (Nat.mul_le_mul_right _ (hr.trans hd)).trans ?_
    rw [Fintype.card_prod, Nat.mul_assoc, Nat.mul_left_comm a]
    exact Nat.mul_le_mul_left _ count
#print axioms threeShiftMaskedRank23
end Q484.MixedSlots
