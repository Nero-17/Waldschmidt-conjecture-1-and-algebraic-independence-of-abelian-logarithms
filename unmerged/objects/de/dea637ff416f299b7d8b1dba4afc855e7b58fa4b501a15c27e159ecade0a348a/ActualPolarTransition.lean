import Q484.HeightFull.ActualPolarFunctions
import Q484.HeightFull.VectorChordAnalytic

namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid Q484.Crystal Filter Topology
set_option maxHeartbeats 1100000

theorem actualPolarTransition {A : Type} [AddCommGroup A]
    {S X Y ζ g : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ η) (d : SlopeDisc S g X Y ζ ⊤)
    (L : PeriodPair) (u : ℂ →+ A) (zeroes : ∀ z, S z = 0 ↔ u z = 0)
    (lat : ∀ z, u z = 0 ↔ z ∈ L.lattice)
    (period : ∀ z, z ∈ L.lattice ↔ ∃ v, Λ v = z)
    (a b : ℤ × ℤ) (leg : Λ a * η b ≠ Λ b * η a)
    (v w : A → ℂ) (P : MvPolynomial (Fin 2) ℂ) (Q : MvPolynomial (Fin 3) ℂ)
    (a₄ a₆ : ℂ)
    (aff : ∀ z, S z ≠ 0 → v (u z) = MvPolynomial.aeval ![X z,Y z / 2] P)
    (orig : w (u 0) = MvPolynomial.aeval ![(0:ℂ),0,1] Q)
    (near : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      let s := -2 * X z / Y z
      let t := -2 / Y z
      w (u z) = MvPolynomial.aeval ![s,t,(1-a₄*s*t-a₆*t^2)⁻¹] Q ∧
      (w (u z) - v (u z)) * s = 1) : False := by
  refine actualPolarFunctions h d L u zeroes lat period a b leg
    (fun t => -v t) (fun t => -w t) (-P) (-Q) a₄ a₆ ?_ ?_ ?_
  · intro z hz
    rw [aff z hz,map_neg]
  · rw [orig,map_neg]
  filter_upwards [near] with z he
  dsimp only at he ⊢
  refine ⟨by rw [he.1,map_neg],?_⟩
  rw [neg_sub_neg]
  exact (eq_div_iff (right_ne_zero_of_mul (show
    (w (u z) - v (u z)) * (-2 * X z / Y z) ≠ 0 by rw [he.2]; exact one_ne_zero))).mpr he.2

#print axioms actualPolarTransition
end Q484.HeightFull
