import Q484.CrystalFull.JetModelJinBase
import Q484.CrystalFull.JetModelJinStep
namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve WeierstrassCurve.Affine Polynomial
set_option maxHeartbeats 1200000
variable {k : Type} [Field k] [DecidableEq k] (D : WeierstrassCurve k)

theorem jetModelJinCoords (x y : k) (h : D.toAffine.Nonsingular x y)
    (d : 2*y+D.a₁*x+D.a₃ ≠ 0) (n : ℕ) :
    let P : D.toAffine.Point := Point.some x y h
    let w : ℕ → k := fun i => jetModelWard D x y i
    (∀ i : ℕ, 0 < i → i ≤ n+2 → i • P ≠ 0 ∧ w i ≠ 0) →
      (x-affineCoords D.toAffine ((n+2) • P) false)*w (n+2)^2 = w (n+1)*w (n+3) := by
  intro P w
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro good
    match n with
    | 0 =>
      change (x-affineCoords D.toAffine ((2:ℕ) • P) false)*w 2^2 = w 1*w 3
      rw [two_smul]
      norm_num [w,jetModelWard]
      exact (jetModelJinDouble D x y h d).1
    | 1 =>
      have c : D.Ψ₃.eval x ≠ 0 := by
        have a := (good 3 (by decide) (by decide)).2
        norm_num [w,jetModelWard] at a
        exact a
      have e := jetModelJinTriple D x y h d c
      change (x-affineCoords D.toAffine ((3:ℕ) • P) false)*w 3^2 = w 2*w 4
      rw [show (3:ℕ) • P = P+P+P by rw [show (3:ℕ) = 2+1 by decide,add_smul,two_smul,one_smul]]
      norm_num [w,jetModelWard]
      rw [e]
      ring
    | m+2 =>
      have ne : affineCoords D.toAffine ((m+3) • P) false ≠ x := by
        intro e
        rcases (trace_slope_coordinate_iff D.toAffine P ((m+3) • P) (by simp [P])
          (good _ (by omega) (by omega)).1).mp e.symm with a | a
        · rw [show m+3 = m+2+1 by omega,add_smul,one_smul] at a
          exact (good (m+2) (by omega) (by omega)).1 (add_right_cancel (a.trans (zero_add P).symm))
        · apply (good (m+4) (by omega) (by omega)).1
          rw [show m+4 = m+3+1 by omega,add_smul,one_smul,a,neg_add_cancel]
      have prod := jetModelJinProduct D x y h ((m+3) • P) (good _ (by omega) (by omega)).1 ne
      dsimp only at prod
      rw [show (m+3) • P+Point.some x y h = (m+4) • P by
            change (m+3) • P+P = _; rw [← succ_nsmul],
          show (m+3) • P-Point.some x y h = (m+2) • P by
            change (m+3) • P-P = _; rw [show m+3=m+2+1 by omega,add_smul,one_smul,add_sub_cancel_right]] at prod
      exact jetModelWardStep _ _ _ _ _ _ _ _ _ _
        (good (m+1) (by omega) (by omega)).2 (good (m+2) (by omega) (by omega)).2
        (ih m (by omega) (fun i hi hle => good i hi (by omega)))
        (ih (m+1) (by omega) (fun i hi hle => good i hi (by omega))) prod
        (jetModelWardShift D x y (m+1))
end Q484.CrystalFull
