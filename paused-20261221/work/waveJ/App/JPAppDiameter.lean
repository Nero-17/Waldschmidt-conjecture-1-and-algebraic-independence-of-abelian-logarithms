import JLAppRoute
namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical
theorem span_pair_error25 {U S : Type} [Fintype S] [Nonempty S]
    (p : S → ℝ × ℝ) (e : S ↪ U) (x : U → ℝ × ℝ)
    (he : ∀ i, x (e i) = p i) {L : ℝ} (tree : TreeSpan x Set.univ L)
    {ρ logD : ℝ} (hρ : 0 ≤ ρ) (hD : 0 ≤ logD) :
    ρ * ((Finset.univ : Finset (S × S)).sup' Finset.univ_nonempty
      (fun z => cartesianLength (p z.1) (p z.2))) * logD ≤ ρ * L * logD := by
  apply mul_le_mul_of_nonneg_right _ hD
  apply mul_le_mul_of_nonneg_left _ hρ
  apply Finset.sup'_le
  intro z _
  simpa only [he] using
    tree_span_distance25 tree (e z.1) (Set.mem_univ _) (e z.2) (Set.mem_univ _)
end Q484.Crystal.NeroFirstCopy
