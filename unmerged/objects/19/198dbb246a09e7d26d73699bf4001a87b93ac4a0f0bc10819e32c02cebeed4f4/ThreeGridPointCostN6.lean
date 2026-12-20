import Q484.HeightFull.ChosenSignedPointArch
import Q484.HeightFull.ChosenSignedPointEnvelope
namespace Q484.ChartPhysical
open Q484.Height Q484.Crystal Q484.CrystalFull Q484.Signed.Direct Q484.Local Q484.Smooth
open scoped PeriodPair
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
theorem threeGridPointCostN6 [DecidableEq ℂ] (S : Finset PeriodPair) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {k F ι A : Type} [Field k] [DecidableEq k] [Field F]
      [DecidableEq F] [NumberField F] (N : ℕ), 0 < N →
    ∀ (D : ι → WeierstrassCurve k) (E : ι → WeierstrassCurve F)
      (e : ∀ i, killedBy N (E i).toAffine.Point ≃+ killedBy N (D i).toAffine.Point)
      (b : ∀ i, (D i).toAffine.Point → F)
      (z : A → ι × Fin 3 → F),
    (∀ i, JetModelSlopeLaw (D i) (E i) (e i) (b i)) →
    (∀ i, Nat.card {P : (D i).toAffine.Point // N • P = 0} = N^2) →
    (∀ i (j : F →+* ℂ), ∃ L ∈ S, ∃ π : ℂ →+ ((E i).map j).toAffine.Point,
      (∀ u, π u = 0 ↔ u ∈ L.lattice) ∧
      (∀ u ∉ L.lattice,
        ℘[L] u = affineCoords ((E i).map j).toAffine (π u) false + ((E i).map j).b₂/12 ∧
        ℘'[L] u = 2*affineCoords ((E i).map j).toAffine (π u) true +
          ((E i).map j).a₁*affineCoords ((E i).map j).toAffine (π u) false + ((E i).map j).a₃) ∧
      Function.Surjective π) →
    (∀ y i, (∀ r, z y (i,r) = 0) ∨ ∃ T : (D i).toAffine.Point, N • T = 0 ∧ T ≠ 0 ∧
      let x := affineCoords (E i).toAffine (jetLabelPoint (e i) T) false
      let a := affineCoords (E i).toAffine (jetLabelPoint (e i) T) true
      ∀ r, z y (i,r) = ![b i T,x+(E i).b₂/12,2*a+(E i).a₁*x+(E i).a₃] r) →
    (∀ y i, IsIntegral ℤ (((12*N^4:ℕ):F)*z y (i,0)) ∧
      IsIntegral ℤ (((12*N^4:ℕ):F)*z y (i,1)) ∧ IsIntegral ℤ (((12*N^4:ℕ):F)*z y (i,2))) →
    (∀ (j : F →+* ℂ) y a, ‖j (z y a)‖ ≤ 2*(C*N)^3) ∧
    jointEnvelope (fun t => ∃ y a, z y a = t)
      (Real.log ((12*N^4:ℕ):ℝ) + Real.log (2*(C*N)^3)) := by
  obtain ⟨C,hC,hb⟩ := signed_finite_period_bounds S
  refine ⟨C,hC,?_⟩
  intro k F ι A _ _ _ _ _ N hn D E e b z law card periods labels integral
  have low : 1 ≤ 2*(C*N)^3 := by
    have hn' : (1:ℝ) ≤ C*N := one_le_mul_of_one_le_of_one_le hC (by exact_mod_cast hn)
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hn')
  have arch (j : F →+* ℂ) (y : A) (a : ι × Fin 3) : ‖j (z y a)‖ ≤ 2*(C*N)^3 := by
    rcases a with ⟨i,r⟩
    rcases labels y i with hz | ⟨T,hT,nt,hz⟩
    · rw [hz,map_zero,norm_zero]
      exact zero_le_one.trans low
    obtain ⟨L,hL,π,ker,coord,surj⟩ := periods i j
    have h := signed_point_arch_fin (D i) (E i) (e i) hn (card i) j L π ker coord surj
      (b i) (law i) hC (hb L hL) T hT nt
    rw [hz]
    fin_cases r
    · exact h 2
    · exact h 0
    · exact h 1
  refine ⟨arch,?_⟩
  simpa only [max_eq_right low] using
    signed_point_envelope z (den := 12*N^4) (by positivity) integral (2*(C*N)^3) arch
#print axioms threeGridPointCostN6
end Q484.ChartPhysical
