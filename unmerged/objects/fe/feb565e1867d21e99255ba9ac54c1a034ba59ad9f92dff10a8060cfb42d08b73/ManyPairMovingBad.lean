import Q484.JointCrystal.ManyPairMovingLong
import Q484.JointCrystal.ManyPairGrid
import Q484.MixedFull.ProductJet
namespace Q484.JointCrystal
open Q484.Arch Q484.Height.MarkedProjection Q484.CrystalFull Q484.HeightFull Q484.Height Q484.Mixed Q484.Smooth MvPolynomial
attribute [local instance] weierstrassAction
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {S L F K U G : Type} [Fintype S] [DecidableEq S] [Field L] [CharZero L]
  [Field F] [Algebra L F] [DecidableEq F] [NormedField K] [CharZero K] {d N : ℕ}
variable {E : Option S → WeierstrassCurve.Affine L}
    (pts : G → ManyNodePoints E F N) (slope : G → Option S × Fin 2 → F)
    (W : Fin d → (Unit × Q484.Height.MarkedProjection.P (fun _ : Option S × Fin 2 => Empty)) → MvPolynomial (Unit × Q484.Height.MarkedProjection.P (fun _ : Option S × Fin 2 => Empty)) L) (q : U → MvPolynomial (Unit × Q484.Height.MarkedProjection.P (fun _ : Option S × Fin 2 => Empty)) L)
theorem manyPairMovingZero (y : G) (hy : ¬manyPairValid pts y) (u : U) (k : Fin d → ℕ) :
    Q484.HeightFull.jetAtPoint (denom (fun _ : Option S × Fin 2 => Empty)) W q (point (manyPairValid pts y) (manyPairValues pts slope y)) u k = 0 := by
  unfold Q484.HeightFull.jetAtPoint
  exact if_neg (fun h => hy ((Q484.Height.MarkedProjection.valid _ _).mp h))

theorem manyPairMovingBad [DecidableEq G] (J : ℕ) (u : U) (a b : JetIndex d J × G)
    (hb : ¬manyPairValid pts b.2) :
    productJet J (fun y => Q484.HeightFull.jetAtPoint (denom (fun _ : Option S × Fin 2 => Empty)) W q
      (point (manyPairValid pts y) (manyPairValues pts slope y)) u) a b = 0 := by
  simp only [productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
  split
  · exact manyPairMovingZero pts slope W q b.2 hb u _
  · rfl
#print axioms manyPairMovingZero
#print axioms manyPairMovingBad
end
end Q484.JointCrystal
