import Q484.JointCrystal.ManyNodeActiveIdeal
import Q484.MixedFull.DivisionRank
namespace Q484.CrystalFull
open Q484.Smooth Q484.Arch Q484.JointCrystal Q484.Readout Matrix
open scoped Classical
set_option maxHeartbeats 1500000
variable {β : Type} [DecidableEq β] {d k r N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
theorem many_arithmetic_register_active {F : Type} [Field F]
    (e : Fin r ≃ Fin k × β × Fin d) (p : Fin k → β × Fin d) (z : Fin k → ℤ)
    (a : Fin k × β) (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (κ : Fin k × β → (ZMod N)ˣ) (τ : F →+* ℂ) (ζ : Fin k × β → F)
    (hζ : ∀ i, τ (ζ i) = ZMod.stdAddChar (κ i).val)
    (χ : Fin k × β → G → G →* Fˣ)
    (hχ : ∀ i x y, (χ i x y : F) = ζ i ^ (∑ j, x.toAdd j * y.toAdd j).val)
    (J L R : ℕ) (hR : 0 < R) (hz : ∀ i, (z i).natAbs ≤ L)
    (A : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ) {δ : ℝ}
    (rows : ℕ) (hr : rows * R^40 ≤ 2 * Fintype.card G)
    (action : ∃ H E, A =
      globalShiftIdeal τ J χ (fun i => curveBoxDual g.val g.isUnit (κ i))
        (fun i => curveBoxDual_bijective g.val g.isUnit (κ i)) (fun i => M i.1) e
        (activeShift (activeEmbedding e p) z) a + H + E ∧
      H.rank ≤ rows * (jetIndices d J).card ∧ ∀ y x, ‖E y x‖ ≤ δ) :
    ∃ (freq : Fin d → ℤ) (low err : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ),
      (∀ j, |freq j| ≤ L) ∧
      low.rank * R^31 ≤ 2 * Fintype.card (JetIndex d J × G) ∧
      (∀ i j, ‖err i j‖ ≤ δ) ∧
      A = globalShiftLetter J
        (fun y : G => ZMod.stdAddChar (∑ j, (freq j : ZMod N) * (g.val.mulVec y.toAdd) j))
        ((M a.1).mulVec (fun j => (freq j : ℂ))) + low + err := by
  obtain ⟨H,E,he,hH,hE⟩ := action
  let freq : Fin d → ℤ := Pi.single (p a.1).2 (manyNodeActiveValue p z a)
  refine ⟨freq,H,E,?_,?_,hE,?_⟩
  · intro j
    have h := manyNodeActiveBound p z a hz
    simp only [freq,Pi.single_apply]
    split
    · simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr h)
    · simp
  · rw [Fintype.card_prod]
    rw [jetIndices_card_eq] at hH
    exact (Nat.mul_le_mul hH (Nat.pow_le_pow_right hR (by decide : 31 ≤ 40))).trans (by
      simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_right (Fintype.card (JetIndex d J)) hr)
  rw [manyNodeActiveIdeal e p z a (fun _ => g.val) (fun _ => g.isUnit) (fun i => M i.1) κ τ ζ hζ χ hχ J] at he
  rw [he]
  congr 3
  · funext y
    simp [manyNodeAxisPhase,curveBoxTransport_apply,freq,Pi.single_apply]
  · unfold manyNodeAxisFlow
    congr 1
    funext j
    simp [freq,Pi.single_apply]
#print axioms many_arithmetic_register_active
end Q484.CrystalFull

