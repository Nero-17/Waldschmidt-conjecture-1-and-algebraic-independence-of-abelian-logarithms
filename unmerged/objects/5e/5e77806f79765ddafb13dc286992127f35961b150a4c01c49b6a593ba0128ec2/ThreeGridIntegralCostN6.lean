import Q484.MixedSlots.ThreeGridPointCostN6
import Q484.HeightFull.ChosenSignedPointFinite
import Q484.HeightFull.ChosenSignedPointIntegral
import Q484.HeightFull.ChosenSignedPointArch
import Q484.HeightFull.ChosenSignedPointEnvelope
namespace Q484.ChartPhysical
open Q484.Height Q484.Crystal Q484.CrystalFull Q484.Signed.Direct Q484.Local Q484.Smooth
open scoped PeriodPair
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
theorem threeGridIntegralCostN6 [DecidableEq ℂ] (S : Finset PeriodPair) :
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
    (∀ i, IsIntegral ℤ (E i).a₁ ∧ IsIntegral ℤ (E i).a₂ ∧ IsIntegral ℤ (E i).a₃ ∧ IsIntegral ℤ (E i).a₄ ∧ IsIntegral ℤ (E i).a₆) →
    (∀ y i, IsIntegral ℤ (((12*N^4:ℕ):F)*z y (i,0)) ∧
      IsIntegral ℤ (((12*N^4:ℕ):F)*z y (i,1)) ∧ IsIntegral ℤ (((12*N^4:ℕ):F)*z y (i,2))) ∧
    (∀ (j : F →+* ℂ) y a, ‖j (z y a)‖ ≤ 2*(C*N)^3) ∧
    jointEnvelope (fun t => ∃ y a, z y a = t)
      (Real.log ((12*N^4:ℕ):ℝ) + Real.log (2*(C*N)^3)) := by
  obtain ⟨C,hC,hcost⟩ := threeGridPointCostN6 S
  refine ⟨C,hC,?_⟩
  intro k F ι A _ _ _ _ _ N hn D E e b z law card periods labels integral
  suffices h : ∀ y i, IsIntegral ℤ (((12*N^4:ℕ):F)*z y (i,0)) ∧
      IsIntegral ℤ (((12*N^4:ℕ):F)*z y (i,1)) ∧ IsIntegral ℤ (((12*N^4:ℕ):F)*z y (i,2)) from
    ⟨h,hcost N hn D E e b z law card periods labels h⟩
  intro y i
  rcases labels y i with hz | ⟨T,hT,nt,hz⟩
  · simp only [hz,mul_zero]
    exact ⟨isIntegral_zero,isIntegral_zero,isIntegral_zero⟩
  obtain ⟨h1,h2,h3,h4,h6⟩ := integral i
  have hx (P : (D i).toAffine.Point) (hp : N • P = 0) (np : P ≠ 0) :
      IsIntegral ℤ ((N:F)^2 * affineCoords (E i).toAffine (jetLabelPoint (e i) P) false) := by
    rw [jetLabelPoint_val (e i) P hp]
    refine signed_torsion_x_integral (E i) h1 h2 h3 h4 h6 N hn _ ((e i).symm ⟨P,hp⟩).property ?_
    intro he
    have eq : (e i).symm ⟨P,hp⟩ = 0 := Subtype.ext he
    exact np (congrArg Subtype.val ((e i).symm.injective (eq.trans (map_zero (e i).symm).symm)))
  have four : IsIntegral ℤ (4:F) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=F) 4)
  have two : IsIntegral ℤ (2:F) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=F) 2)
  have h := signed_point_integral_fin (D i) (E i) (e i) hn (card i) (b i) (law i)
    (by unfold WeierstrassCurve.b₂; exact (h1.pow 2).add (four.mul h2))
    (by unfold WeierstrassCurve.b₄; first | exact (two.mul h4).add (h1.mul h3) | exact (h1.mul h3).add (two.mul h4))
    (by unfold WeierstrassCurve.b₆; exact (h3.pow 2).add (four.mul h6)) hx T hT nt
  rw [hz,hz,hz]
  exact ⟨h 2,h 0,h 1⟩
#print axioms threeGridIntegralCostN6
end Q484.ChartPhysical
