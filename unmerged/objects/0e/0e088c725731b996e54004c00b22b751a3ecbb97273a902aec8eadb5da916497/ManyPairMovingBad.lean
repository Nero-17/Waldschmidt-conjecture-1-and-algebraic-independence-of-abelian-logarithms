import Q484.JointCrystal.ManyPairMovingLong
import Q484.JointCrystal.ManyPairGrid
import Q484.MixedFull.ProductJet
namespace Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.CrystalFull Q484.HeightFull Q484.Height Q484.Mixed Q484.Smooth MvPolynomial
attribute [local instance] weierstrassAction
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {S L F K U G : Type} [Fintype S] [DecidableEq S] [Field L] [CharZero L]
  [Field F] [Algebra L F] [DecidableEq F] [NormedField K] [CharZero K] {d N : ℕ}
local notation "Lab" => (fun _ : Option S × Fin 2 => Empty)
local notation "Vars" => (Unit × P Lab)
variable {E : Option S → WeierstrassCurve.Affine L}
    (pts : G → ManyNodePoints E F N) (slope : G → Option S × Fin 2 → F)
    (W : Fin d → Vars → MvPolynomial Vars L) (q : U → MvPolynomial Vars L)
theorem manyPairMovingZero (y : G) (hy : ¬manyPairValid pts y) (u : U) (k : Fin d → ℕ) :
    jetAtPoint (denom Lab) W q (point (manyPairValid pts y) (manyPairValues pts slope y)) u k = 0 := by
  unfold jetAtPoint
  exact if_neg (fun h => hy ((valid _ _).mp h))

theorem manyPairMovingBad [DecidableEq G] (J : ℕ) (u : U) (a b : JetIndex d J × G)
    (ha : ¬manyPairValid pts a.2) (hb : ¬manyPairValid pts b.2) :
    productJet J (fun y => jetAtPoint (denom Lab) W q
      (point (manyPairValid pts y) (manyPairValues pts slope y)) u) a b = 0 := by
  simp only [productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
  split
  · exact manyPairMovingZero pts slope W q _ (by assumption) u _
  · rfl
#print axioms manyPairMovingZero
#print axioms manyPairMovingBad
end
end Q484.JointCrystal
