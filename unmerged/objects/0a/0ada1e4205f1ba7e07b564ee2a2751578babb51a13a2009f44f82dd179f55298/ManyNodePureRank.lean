import Q484.JointCrystal.ManyNodePureSplit
import Q484.SingleCrystal.ChainJetPullError
namespace Q484.JointCrystal
open Q484.Crystal Q484.Readout Q484.Arch Q484.Compression Matrix
open scoped Classical Kronecker Fin.CommRing
noncomputable section
set_option maxHeartbeats 900000

theorem manyNodePureRank {F I J Y : Type} [Field F]  [Fintype Y]
    {d l N : ℕ} [NeZero N] (h : Fin d ≃ Col I J)
    (S : Finset (Fin l → ℕ)) (idx : Y ≃ (Fin d → ZMod N) × ↥S)
    (U : Matrix (FullGrid (Fin 2) N × ↥S) (FullGrid (Fin 2) N × ↥S) F) (V : Matrix Y Y F)
    (jet : ∃ c, V = shiftedJet S idx 1 c)
    (block : ∀ y x, (idx y).1 = (idx x).1 →
      V y x = U (curvePureSource h () (idx y).1,(idx y).2) (curvePureSource h () (idx y).1,(idx x).2))
    (ψ : F →+* ℂ) (b : FullGrid (Fin 2) N → (Fin l → ℕ) → ℂ)
    {bad q : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : bad*q ≤ Fintype.card (FullGrid (Fin 2) N))
    (decomp : ∃ M E, U.map ψ = shiftedJet S (Equiv.refl _) 1 b + M + E ∧
      M.rank ≤ bad*S.card ∧ ∀ y x, ‖E y x‖ ≤ ε)
    (uJet : ∃ c, U = shiftedJet S (Equiv.refl _) 1 c) :
    let rows := Fintype.card (Fin d → ZMod N) / Fintype.card (FullGrid (Fin 2) N) * bad
    rows * q ≤ Fintype.card (Fin d → ZMod N) ∧
    ∃ M E, V.map ψ = shiftedJet S idx 1 (b ∘ curvePureSource h ()) + M + E ∧
      M.rank ≤ rows * S.card ∧ ∀ y x, ‖E y x‖ ≤ ε := by
  intro rows
  have hr : rows = Fintype.card (curvePureFiber h N) * bad := by
    unfold rows
    rw [Fintype.card_congr (curvePureSplit (N := N) h), Fintype.card_prod,
      Nat.mul_div_cancel _ (Fintype.card_pos)]
  rw [hr]
  constructor
  · rw [Fintype.card_congr (curvePureSplit (N := N) h),Fintype.card_prod,mul_assoc]
    exact Nat.mul_le_mul_left _ hbad
  · rw [mul_assoc]
    exact curveJetPullError S idx (curvePureSplit (N := N) h)
      (curvePureSource h ()) (fun _ => rfl) U V jet block ψ b hε decomp uJet

#print axioms manyNodePureRank
end
end Q484.JointCrystal

