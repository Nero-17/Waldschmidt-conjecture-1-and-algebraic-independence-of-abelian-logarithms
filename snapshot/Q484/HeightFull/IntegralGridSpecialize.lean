import Q484.HeightFull.IntegralGridLiftChart

namespace Q484.HeightGrid
open Q484.Crystal Q484.Readout MvPolynomial
noncomputable section
variable {I J X Y F K : Type} [Field F] [CharZero F] [Field K] [CharZero K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (r : ℕ) (total : Matrix Y X F) (x : MarkParam I J → F)
    (T : Word I J r → Matrix Y X (MvPolynomial (MarkParam I J) F))

def specializedEndpoint :=
  liftEndpoint r total (fun w => (T w).map (eval x))

theorem specializedEndpoint_total :
    directionEndpoint r (specializedEndpoint r total x T) = total :=
  direction_liftEndpoint _ _ _

theorem specializedEndpoint_chart (ρ : F →+* K)
    (w : Word I J r) (i : Y) (j : X) :
    ρ (specializedEndpoint r total x T w i j) =
      eval (ρ ∘ x) (MvPolynomial.map ρ
        (chartWords r id (C (total i j)) (fun l => T l i j) w)) := by
  have e (P : MvPolynomial (MarkParam I J) F) :
      ρ (eval x P) = eval (ρ ∘ x) (MvPolynomial.map ρ P) := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp,hq]
    | mul_X p a hp => simp [hp]
  rw [← e]
  exact liftEndpoint_chart r total (fun l => (T l).map (eval x)) i j ρ
    (ρ.comp (eval x)) id (C (total i j)) (fun l => T l i j)
    (by simp) (fun _ _ => rfl) w

#print axioms specializedEndpoint_chart
end
end Q484.HeightGrid
