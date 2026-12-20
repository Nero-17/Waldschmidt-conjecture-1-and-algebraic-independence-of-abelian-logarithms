import Q484.HeightFull.ChosenSymbolicJet
import Q484.HeightFull.JetAtPoint
namespace Q484.JointCrystal
open Q484.HeightGrid Q484.HeightFull Q484.Mixed MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {T P L F V U : Type} [Fintype T] [Fintype P] [Field L] [Field F] [Algebra L F]
    {d : ℕ} (denom : T → P)
    (W : Fin d → T × P → MvPolynomial (T × P) (MvPolynomial V F))
    (q : U → MvPolynomial (T × P) L) (point : T → P → F)

def manyPairSymbolicJet (u : U) (k : Fin d → ℕ) : MvPolynomial V F :=
  if ∀ t, point t (denom t) ≠ 0 then
    chosenSymbolicJet W (MvPolynomial.map (C.comp (algebraMap L F)) (q u))
      (fun j => C (point j.1 j.2 / point j.1 (denom j.1))) k
  else 0

theorem manyPairSymbolicJet_eval (z : V → F)
    (A : Fin d → T × P → MvPolynomial (T × P) L)
    (hw : ∀ i j, MvPolynomial.map (eval z) (W i j) = MvPolynomial.map (algebraMap L F) (A i j))
    (u : U) (k : Fin d → ℕ) :
    eval z (manyPairSymbolicJet denom W q point u k) = jetAtPoint denom A q point u k := by
  unfold manyPairSymbolicJet jetAtPoint
  split
  · rw [orbitBaseJet_mixed]
    have he : eval₂Hom (RingHom.id F) z = eval z := by ext <;> simp
    have hq : (eval z).comp (C.comp (algebraMap L F)) = algebraMap L F := by
      ext x
      simp
    have h := chosenSymbolicJet_eval (RingHom.id F) z W
      (MvPolynomial.map (C.comp (algebraMap L F)) (q u))
      (fun j => C (point j.1 j.2 / point j.1 (denom j.1))) k
    dsimp only at h
    rw [he] at h
    simp only [hw,map_map,hq,Function.comp_def,eval_C] at h
    exact h
  · exact map_zero _

#print axioms manyPairSymbolicJet_eval
end
end Q484.JointCrystal
