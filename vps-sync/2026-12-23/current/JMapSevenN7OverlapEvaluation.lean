import JMapSevenN7GraphDefinitionsOnly
import Q484Recovery021

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

/-- Integral representatives in two charts of the same point already force the
transition coordinate to be a unit. In particular all ties in a normalized
representative give compatible evaluations, without a choice of preferred chart. -/
theorem n7OverlapEvaluation {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {I K O : Type} [Field K] [CommRing O] (baseMap : O →+* valuationSubring p L)
    (y : Spec (.of L) ⟶ space I K) (j r : I) (hj : inChart y j) (hr : inChart y r)
    (a b : I → valuationSubring p L)
    (ha : ∀ k, (a k : L) = affineCoord y j hj k)
    (hb : ∀ k, (b k : L) = affineCoord y r hr k)
    (Cj Cr : Ideal (MvPolynomial I O))
    (Fj : (MvPolynomial I O ⧸ Cj) →+* valuationSubring p L)
    (Fr : (MvPolynomial I O ⧸ Cr) →+* valuationSubring p L)
    (ej : Fj.comp (Ideal.Quotient.mk Cj) = n7_chart_map baseMap a)
    (er : Fr.comp (Ideal.Quotient.mk Cr) = n7_chart_map baseMap b) :
    let zj := fun k => Ideal.Quotient.mk Cj (MvPolynomial.X k)
    let zr := fun k => Ideal.Quotient.mk Cr (MvPolynomial.X k)
    let cj := (Ideal.Quotient.mk Cj).comp MvPolynomial.C
    let cr := (Ideal.Quotient.mk Cr).comp MvPolynomial.C
    let m := algebraMap (MvPolynomial I O ⧸ Cj) (Localization.Away (zj r))
    ∀ (u : Localization.Away (zj r)) (θ : (MvPolynomial I O ⧸ Cr) →+* Localization.Away (zj r)),
    m (zj r) * u = 1 → (∀ k, θ (zr k) = m (zj k) * u) → θ.comp cr = m.comp cj →
    ‖(Fj (zj r) : L)‖ = 1 ∧
    ∃! G : Localization.Away (zj r) →+* valuationSubring p L,
      G.comp m = Fj ∧ G.comp θ = Fr := by
  intro zj zr cj cr m u θ hu ht hc
  have valj (k : I) : Fj (zj k) = a k := by
    change (Fj.comp (Ideal.Quotient.mk Cj)) (MvPolynomial.X k) = _
    rw [ej]
    simp [n7_chart_map]
  have valr (k : I) : Fr (zr k) = b k := by
    change (Fr.comp (Ideal.Quotient.mk Cr)) (MvPolynomial.X k) = _
    rw [er]
    simp [n7_chart_map]
  obtain ⟨w,hw,_,hwNorm,hchange⟩ := n7_chart_unit y j r hj hr a b ha hb
  have hwj : Fj (zj r) = (w : valuationSubring p L) := (valj r).trans hw.symm
  refine ⟨by rw [hwj]; exact hwNorm, ?_⟩
  obtain ⟨G,hG,uniq⟩ := n7_unit_extension Fj (zj r) (by rw [hwj]; exact w.isUnit)
  have gm (d : MvPolynomial I O ⧸ Cj) : G (m d) = Fj d := DFunLike.congr_fun hG d
  have gu : G u = (↑w⁻¹ : valuationSubring p L) := by
    have h : G u * (w : valuationSubring p L) = 1 := by
      rw [mul_comm, ← hwj, ← gm, ← map_mul, hu, map_one]
    exact left_inv_eq_right_inv h w.mul_inv
  refine ⟨G,⟨hG,?_⟩,fun H hH => uniq H hH.1⟩
  have eq : (G.comp θ).comp (Ideal.Quotient.mk Cr) = Fr.comp (Ideal.Quotient.mk Cr) := by
    apply MvPolynomial.ringHom_ext
    · intro d
      have hcd : θ (cr d) = m (cj d) := DFunLike.congr_fun hc d
      change G (θ (cr d)) = Fr (cr d)
      rw [hcd,gm]
      change (Fj.comp (Ideal.Quotient.mk Cj)) (MvPolynomial.C d) =
        (Fr.comp (Ideal.Quotient.mk Cr)) (MvPolynomial.C d)
      rw [ej,er]
      simp [n7_chart_map]
    · intro k
      change G (θ (zr k)) = Fr (zr k)
      rw [ht,map_mul,gm,valj,gu,valr,mul_comm]
      exact (hchange k).2.1.symm
  apply RingHom.ext
  intro d
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective d
  exact DFunLike.congr_fun eq q

#print axioms n7OverlapEvaluation
end
end Q484.PackSeven
