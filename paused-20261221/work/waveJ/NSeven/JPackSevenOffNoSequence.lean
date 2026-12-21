import JPackSevenOffSequence
import JPackSevenFlat
import JPackSevenDoubleCompare
open Q484.Main CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem n7_off_no_sequence (model : N7ReductionCorpetInput)
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
    [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
    (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) (I : Type) [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom) (i j : I) :
    ∀ P : ℕ → N7OffChartPoint A L f i j,
    Tendsto (fun n => n7_dm_dist M π
      {v : I → valuationSubring p L | ∃ (Q : A.pointsOver L)
        (h : inChart (Q.toMul.left ≫ f) j),
        ∀ k, (v k : L) = affineCoord (Q.toMul.left ≫ f) j h k}
      i (n7_off_coordinates (p := p) f i j (P n))
      ⟨(P n).val,(P n).property.2.2.choose,fun _ => rfl⟩) atTop (𝓝 0) → False := by
  intro P hlim
  letI : IsDiscreteValuationRing (n7_integer_ring M) := n7_integer_dvr M
  let O := n7_integer_ring M
  let S := {v : I → valuationSubring p L | ∃ (Q : A.pointsOver L)
    (h : inChart (Q.toMul.left ≫ f) j),
    ∀ k, (v k : L) = affineCoord (Q.toMul.left ≫ f) j h k}
  let D := integralChartIdeal S
  let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp (n7_integer_map M)
  let x := fun t : I => Ideal.Quotient.mk D (MvPolynomial.X t)
  let R := N7ChartRing c x
  let z := Ideal.Quotient.mk (RingHom.ker (n7_chart_map c x)) (MvPolynomial.X i)
  let J := JPGeoSatIdeal (algebraMap O R π) (Ideal.span (Set.range (fun _ : Unit => z)))
  let a := fun n => n7_off_coordinates (p := p) f i j (P n)
  have hinj : Function.Injective (n7_integer_map M) := by
    intro b d h
    exact Subtype.ext (Subtype.ext (congrArg (fun v : valuationSubring p L => (v : L)) h))
  have hfac : ∀ b : n7_integer_ring M, b ≠ 0 → ∃ u : (n7_integer_ring M)ˣ, ∃ n : ℕ, b = (u : n7_integer_ring M) * π ^ n := by
    intro b hb
    obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hirr
    exact ⟨u,n,hu⟩
  have ht (n : ℕ) : ∃ k : ℕ, 0 < k ∧ k • (P n).val = 0 := (P n).property.1
  have hj (n : ℕ) : inChart ((P n).val.toMul.left ≫ f) j := (P n).property.2.2.choose
  have ha (n : ℕ) (k : I) : (a n k : L) = affineCoord ((P n).val.toMul.left ≫ f) j (hj n) k := rfl
  have he (n : ℕ) : ∀ u ∈ D, MvPolynomial.aeval (a n) u = 0 :=
    integralChartIdeal_eval (show a n ∈ S from ⟨(P n).val,(P n).property.2.2.choose,fun _ => rfl⟩)
  have h := model p L dense K M π hirr A I f hf i j (n7_chart_flat (n7_integer_map M) hinj S)
    (saturated_quotient_flat π (Ideal.span (Set.range (fun _ : Unit => z))) hfac)
    (n7_generic_fiber (algebraMap O R π) (Ideal.span (Set.range (fun _ : Unit => z))))
    (fun n => (P n).val) ht hj a ha he hlim
  exact h.exists.elim (fun n hn => hn (P n).property.2.1)

end Q484.PackSeven




