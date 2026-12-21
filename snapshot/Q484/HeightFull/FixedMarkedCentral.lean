import Q484.HeightFull.GridSplitValues
namespace Q484.Height
open ComplexFactor MarkedProjection Q484.Crystal Q484.Mixed
variable {I : Type} [LinearOrder I]
theorem fixedMarkedCentral {K : Type} [Field K] (ι : K →+* ℂ)
    (a : ∀ i : I, upperMarks i → Kˣ)
    (E : EllipticChart (Labels (upperMarks (I := I))))
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods E.S Λ quasi) (z t : I → ℂ) :
    ∃ γ : PairIndex I → ℂ, ∀ (i : I) (j : upperMarks i),
      ι (a i j : K) * sigmaInverse E.S (z i) (E.q (.inl i) j) =
        Complex.exp (centerExtend γ (.inl i) j - t i * E.q (.inl i) j) := by
  let c (i : I) (j : upperMarks i) :=
    ι (a i j : K) * sigmaInverse E.S (z i) (E.q (.inl i) j)
  refine ⟨fun r => Complex.log (c r.val.1 ⟨r.val.2,r.property⟩) +
    t r.val.1 * E.q (.inl r.val.1) ⟨r.val.2,r.property⟩,?_⟩
  intro i j
  change c i j = Complex.exp (Complex.log (c i j) + t i * E.q (.inl i) j - t i * E.q (.inl i) j)
  rw [add_sub_cancel_right]
  symm
  apply Complex.exp_log
  exact mul_ne_zero ((map_ne_zero ι).mpr (a i j).ne_zero)
    (div_ne_zero (mul_ne_zero (h.nz _) (h.nz _)) (h.nz _))
#print axioms fixedMarkedCentral
end Q484.Height
