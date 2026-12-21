import Q484.HeightFull.ChosenModelIdeal
import Q484.HeightFull.ChosenEraseRows
import Q484.MixedFull.ProductJet

namespace Q484.JointCrystal
open Q484.Mixed Q484.Local Q484.Smooth Q484.Arch Q484.HeightGrid Q484.Readout
open Q484.Tensor Q484.Criterion MvPolynomial NumberField
open scoped Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {F V G : Type} [Field F] [NumberField F] [Fintype G] [DecidableEq G] {d J : ℕ}

theorem manyPairAtlasReplDen (poly : G → (Fin d → ℕ) → MvPolynomial V F)
    (π : Equiv.Perm (JetIndex d J × G)) (mask : Finset (JetIndex d J × G))
    (corr lift : Matrix (JetIndex d J × G) (JetIndex d J × G) F)
    {D E L : Ideal (𝓞 F)}
    (hp : ∀ y k, (∑ i, k i) ≤ J → gridIdealClear D (poly y k))
    (hc : ∀ i j, IdealClears E (corr i j)) (hl : ∀ i j, IdealClears L (lift i j)) :
    let repl := eraseRows mask (waveShear π (productJet J poly)) *
      (waveShear π corr).map (MvPolynomial.C : F →+* MvPolynomial V F) + lift.map MvPolynomial.C
    ∀ i j, gridIdealClear (D*E*L) (repl i j) := by
  have raw (i j : JetIndex d J × G) : gridIdealClear D (productJet J poly i j) := by
    simp only [productJet,shiftedJet,Matrix.of_apply,globalJetOrder,Equiv.coe_fn_mk]
    rw [apply_ite (gridIdealClear D)]
    split
    · apply hp
      refine (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (j.1.val t))).trans ?_
      exact (Nat.le_succ _).trans i.1.property
    · exact gridIdealClear.zero _
  have erased (i j : JetIndex d J × G) :
      gridIdealClear D (eraseRows mask (waveShear π (productJet J poly)) i j) := by
    rw [eraseRows, Matrix.of_apply]
    split
    · exact gridIdealClear.zero _
    · exact raw (π i) (π j)
  have fixed (i j : JetIndex d J × G) : gridIdealClear E
      ((waveShear π corr).map (MvPolynomial.C : F →+* MvPolynomial V F) i j) :=
    gridIdealClear.of_scalar (hc (π i) (π j))
  intro repl i j
  unfold repl
  rw [Matrix.add_apply]
  exact ((gridIdealClear.matrix_mul erased fixed i j).restrict Ideal.mul_le_left).add
    ((gridIdealClear.of_scalar (hl i j)).restrict Ideal.mul_le_right)

theorem manyPairAtlasMulNorm {D E : Ideal (𝓞 F)} (hd : D ≠ ⊥) (he : E ≠ ⊥) :
    normalizedLogNorm (D * E) = normalizedLogNorm D + normalizedLogNorm E := by
  unfold normalizedLogNorm
  rw [map_mul,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hd))
    (Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp he)),add_div]

#print axioms manyPairAtlasReplDen
#print axioms manyPairAtlasMulNorm
end Q484.JointCrystal
