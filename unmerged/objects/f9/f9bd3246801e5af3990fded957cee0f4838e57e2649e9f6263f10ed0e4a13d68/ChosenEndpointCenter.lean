import Q484.HeightFull.ChosenEndpointPhysical
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.CrystalFull Matrix
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : F)
    (z : MarkParam I J → K) (c : I → F)
    (row col : J → I) (S : PowerSeries F) (y : I → Fin 3 → K) (e : Fin d ≃ Col I J)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 900000

open MvPowerSeries

def chosenPhysicalCenter (b : J) (j : Fin d) :=
  let t := chosenPhysicalTangent (σ (n:F)) (Pi.single (e j) 1)
  t (.center b) - z (.inr (col b)) * t (.log (row b) 0) +
    z (.inl (.inl (col b,0))) * t (.log (row b) 1)

def chosenPhysicalCenterLog (b : J) : MvPowerSeries (Fin d) K :=
  C (σ (n:F) * σ (x (.inl ())) * z (.inl (.inr b))) +
    ∑ j, C (chosenPhysicalCenter σ n z row col e b j) * X j

theorem chosenCenterLog_eq (b : J) :
    let v := fun j s => shearMatrix row col z s (e j)
    let φ := chosenActualMap x σ n g₂ v z c
    (∑ j, C (-σ (n:F) * v j (.center b)) * X j) +
      chosenTorusLinear φ n b = chosenPhysicalCenterLog x σ n z row col e b := by
  intro v φ
  have h (j : Fin d) : chosenPhysicalCenter σ n z row col e b j =
      -σ (n:F) * v j (.center b) + σ (n:F) * v j .scalar * z (.inl (.inr b)) :=
    ((chosenPhysicalVelocity row col z σ n e).2 b j).symm
  unfold chosenTorusLinear φ
  rw [map_mul (chosenActualMap x σ n g₂ v z c),map_mul MvPolynomial.C,
    map_mul (chosenActualMap x σ n g₂ v z c),chosenActualMap_C,chosenActualMap_X,chosenActualMap_log]
  simp only [chosenPhysicalCenterLog,h,chosenPowerChart,Function.comp_apply,map_add,map_mul,
    map_neg,add_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
  have hh : ∑ j, C (σ (n:F)) * (C (v j .scalar) * X j) * C (z (.inl (.inr b))) =
      ∑ j, C (σ (n:F)) * C (v j .scalar) * C (z (.inl (.inr b))) * X j := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hh]
  ring

def chosenPhysicalH (w : Fin 3 → MvPowerSeries (Fin d) K) (i : I) : MvPowerSeries (Fin d) K :=
  fun k => ∑' l : ℕ, coeff k (C (z (.inl (.inl (i,0)))) ^ (l+1) *
    MvPolynomial.eval₂Hom (C.comp σ) w (psiHKernel g₂ l))

theorem chosenPhysicalH_eq (u : Fin d → Col I J → K) (w : Fin 3 → MvPowerSeries (Fin d) K) (i : I) :
    chosenHValue (chosenActualMap x σ n g₂ u z c) g₂ w i = chosenPhysicalH σ g₂ z w i := by
  have hc : (chosenActualMap x σ n g₂ u z c).comp (MvPolynomial.C.comp MvPolynomial.C) =
      C.comp σ := by
    apply RingHom.ext
    exact chosenActualMap_C x σ n g₂ u z c
  unfold chosenHValue chosenPhysicalH
  simp only [chosenActualMap_log,hc]
  rfl
#print axioms chosenCenterLog_eq
#print axioms chosenPhysicalH_eq
end
end Q484.Signed.Direct
