import Q484.Perimeter.Conclusion

namespace Q484.Perimeter.Scalar
open Q484.Spectral (cartesianLength)
open Q484.Tensor (δ)
open scoped Classical
noncomputable section

theorem rational_supported_alphabet_U30 {Δ : Set (ℝ × ℝ) → ℝ}
    (G : WholePlane ℚ Δ) (bits : G.bits)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b)
    (S : Type) [Fintype S] [DecidableEq S] (p : S → ℝ × ℝ)
    (hp : Function.Injective p) (ap : 0 < Δ (Set.range p))
    (I : Set S) (hi : I.Nonempty) (D : Type) [Fintype D] [Nonempty D] :
    Δ (Set.range p) * (Real.log ((G.atSites S p hp ap).value
      (fun i => i ∈ I → D) (fullDiagonal I D)) / Real.log 2) =
      δ (p '' I) * (Real.log (Fintype.card D) / Real.log 2) := by
  have hd := G.diagonals_of_bits bits
  have he := rational_perimeter G hd pos pair
  exact (hd S p hp ap I hi D).trans
    (congrArg (fun z : ℝ => z * (Real.log (Fintype.card D) / Real.log 2))
      (he (p '' I) ((Set.toFinite I).image p) (hi.image p)))

end
end Q484.Perimeter.Scalar
#print axioms Q484.Perimeter.Scalar.rational_supported_alphabet_U30

