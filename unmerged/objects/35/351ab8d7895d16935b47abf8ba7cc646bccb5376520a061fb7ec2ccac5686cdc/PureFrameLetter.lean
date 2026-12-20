import Q484.HeightFull.JetAtPoint
import Q484.HeightFull.HJetDerivation
import Q484.PositiveSection.ZeroWordEval
namespace Q484.JointCrystal
open Q484.Mixed Q484.HeightFull Q484.HeightGrid Q484.PositiveSection Q484.Readout
open Q484.Local MvPolynomial
open scoped Classical
set_option maxHeartbeats 1500000
variable {T P K F U : Type} [Fintype T] [Fintype P] [Field K] [Field F] [CharZero F]
    [Algebra K F] {d : ℕ}

theorem pureFrameLetter (denom : T → P) (W : Fin d → T × P → MvPolynomial (T × P) K)
    (q : U → MvPolynomial (T × P) K) (point : T → P → F)
    (hp : ∀ t, point t (denom t) ≠ 0) (u : U) (k : Fin d → ℕ) :
    let D := hjetField (fun i j => MvPolynomial.map (algebraMap K F) (W i j))
    let x := fun j : T × P => point j.1 j.2 / point j.1 (denom j.1)
    jetAtPoint denom W q point u k =
      letterCoeff (MvPolynomial.map (algebraMap K F) (q u))
        (fun j => algebraicJet (fun i => D i) (aeval x) (X j)) k := by
  intro D x
  rw [jetAtPoint_on denom W q point hp, orbitBaseJet_mixed, ← zeroWordJet D (aeval x) X]
  have ha : ∀ p : MvPolynomial (T × P) F, aeval X p = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q h h' => rw [map_add,h,h']
    | mul_X p j h => rw [map_mul,h,aeval_X]
  rw [ha]
  simp only [mixedJetPoly, zeroWordSum, algebraicJet, wordCoefficient, map_sum,
    apply_ite, map_zero, map_mul, eval_C, aeval_eq_eval, div_eq_mul_inv, D, x,
    show (fun i => ⇑(hjetField (fun i j => MvPolynomial.map (algebraMap K F) (W i j)) i)) =
      (fun i p => ∑ j, MvPolynomial.map (algebraMap K F) (W i j) * pderiv j p) by
        funext i p; exact hjetField_apply _ _ _]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [mul_comm]

#print axioms pureFrameLetter
end Q484.JointCrystal
