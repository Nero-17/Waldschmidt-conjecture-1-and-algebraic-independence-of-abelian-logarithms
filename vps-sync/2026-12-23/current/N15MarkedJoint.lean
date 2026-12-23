import Q484Recovery136
import Q484Recovery137Cond
import Q484Recovery138Cond

namespace Q484.N15
open MvPolynomial Q484.Quant

/-- Lines 1385–1389. One multiplier for the entire finite marking,
independent of the polynomial, the height threshold and the input point. -/
theorem n15MarkedJoint {I A : Type*} [Finite I] [AddCommGroup A]
    {σ M : Type} [NormedField M] [IsUltrametricDist M]
    (mark : I → A) (disk : I → AddSubgroup A)
    (localChoice : ∀ i, ∃ n : ℕ, 0 < n ∧ n • mark i ∈ disk i) :
    ∃ c : ℕ, 0 < c ∧
      (∀ i, c • mark i ∈ disk i ∧ ∀ n : ℕ, c ∣ n → n • mark i ∈ disk i) ∧
      ∀ (r : ℕ) (f : MvPolynomial σ ℤ), f ≠ 0 → f.totalDegree ≤ r →
      ∀ (H : ℝ), 2 ≤ H → (∀ m, |(f.coeff m : ℝ)| ≤ H) →
      ∀ (D : ℝ), 0 < D → ∀ z : σ → M,
        let g := clearMarked c r f
        g.support = f.support ∧ g ≠ 0 ∧
        g.totalDegree = f.totalDegree ∧ g.totalDegree ≤ r ∧
        eval (fun i => (c : M) * z i) (MvPolynomial.map (algebraMap ℤ M) g) =
          (c : M)^r * eval z (MvPolynomial.map (algebraMap ℤ M) f) ∧
        (∀ m, |(g.coeff m : ℝ)| ≤ (c : ℝ)^r * H) ∧
        Real.log ((c : ℝ)^r * H) ^ D ≤
          (1 + r * Real.log c / Real.log 2) ^ D * Real.log H ^ D ∧
        (IntegralMeasure (fun i => (c : M) * z i) r D → IntegralMeasure z r D) := by
  obtain ⟨c,hc,hdisk,clear⟩ := clearMarkedActual (σ := σ) mark disk localChoice
  refine ⟨c,hc,hdisk,?_⟩
  intro r f hf hr H hH hcoeff D hD z g
  obtain ⟨hs,hn,he,hle,hm⟩ := clear r f hf hr
  have weight (m : σ →₀ ℕ) :
      g.coeff m = f.coeff m * (c : ℤ) ^ (r - ∑ i ∈ m.support, m i) :=
    (hm m).1
  obtain ⟨hbound,hlog⟩ := recovery138_height f g hc hH hD hcoeff weight
  refine ⟨hs,hn,he,hle,?_,hbound,hlog,fun h => recovery138_measure hc hD h⟩
  have eq : g = n15ClearScale f r (c : ℤ) := rfl
  rw [eq]
  simpa only [map_natCast] using
    n15_clear_scale_eval (algebraMap ℤ M) f r (c : ℤ) z hr

#print axioms n15MarkedJoint
end Q484.N15
