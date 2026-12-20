import Q484.HeightFull.ActualPolarNonzero
import Q484.HeightFull.VectorChordAnalytic

namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid Q484.Crystal Filter Topology
set_option maxHeartbeats 1100000

theorem actualPolarFunctions {A : Type} [AddCommGroup A]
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
      v (u z) - w (u z) = 1 / s) : False := by
  refine actualPolarNonzero h d L u zeroes lat period a b leg v w ?_ ?_
    (near.mono fun _ he => he.2)
  · intro z hz
    have hn := mt (zeroes z).mp hz
    obtain ⟨hx,hy⟩ := vectorChordAffine d z hn
    have ha := vectorChordPolynomial P (fun t => ![X t,Y t / 2]) z (by
      intro i
      fin_cases i
      · exact hx
      · exact hy.div analyticAt_const (by norm_num : (2 : ℂ) ≠ 0))
    apply ha.differentiableAt.congr_of_eventuallyEq
    filter_upwards [(d.ds _ trivial hn).continuousAt.eventually_ne hn] with t ht
    exact aff t ht
  obtain ⟨x,y,hx,hy,x₀,y₀,ev⟩ := vectorChordInfinity d h.simple
  let s := fun t => -2 * x t
  let q := fun t => -2 * y t
  have hs : AnalyticAt ℂ s 0 := analyticAt_const.mul hx
  have hq : AnalyticAt ℂ q 0 := analyticAt_const.mul hy
  have ha := vectorChordPolynomial Q
    (fun t => ![s t,q t,(1-a₄*s t*q t-a₆*q t^2)⁻¹]) 0 (by
      intro i
      fin_cases i
      · exact hs
      · exact hq
      · exact ((analyticAt_const.sub ((analyticAt_const.mul hs).mul hq)).sub
          (analyticAt_const.mul (hq.pow 2))).inv (by simp [s,q,x₀,y₀]))
  apply ha.congr
  filter_upwards [eventually_nhdsWithin_iff.mp (ev.and near)] with t ht
  by_cases h₀ : t = 0
  · subst t
    rw [orig]
    simp [s,q,x₀,y₀]
  obtain ⟨⟨_,ex,ey⟩,he⟩ := ht h₀
  simp only [s,q,ex,ey,← mul_div_assoc,mul_one,he.1]

#print axioms actualPolarFunctions
end Q484.HeightFull

