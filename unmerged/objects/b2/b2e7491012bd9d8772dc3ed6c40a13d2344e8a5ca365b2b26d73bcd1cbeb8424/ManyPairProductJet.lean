import Q484.MixedFull.ProductJet
import Q484.HeightComplex.GridNodeMass
namespace Q484.JointCrystal
open Q484.Local Q484.Mixed Q484.Smooth Q484.Arch Q484.Signed.Direct Q484.HeightGrid Q484.Readout MvPolynomial
open scoped Classical
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {F G V : Type} [Field F] [NumberField F] [DecidableEq G] {d J : ℕ}

theorem manyPairProductJet (a : G → (Fin d → ℕ) → MvPolynomial V F)
    (σ : F →ₐ[ℚ] ℂ) {D : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ y k, (∑ t, k t) ≤ J → (a y k).totalDegree ≤ D ∧ nodeMass σ 1 (a y k) ≤ B)
    (i j : JetIndex d J × G) :
    (productJet J a i j).totalDegree ≤ D ∧ nodeMass σ 1 (productJet J a i j) ≤ B := by
  simp only [productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
  split_ifs
  · apply hp
    refine (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (j.1.val t))).trans ?_
    exact (Nat.le_succ _).trans i.1.property
  · simp [nodeMass,hB]

#print axioms manyPairProductJet
end Q484.JointCrystal
