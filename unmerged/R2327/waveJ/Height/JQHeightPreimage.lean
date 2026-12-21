import JMHeightClosed
import JPHeightBasic

open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Height.SegreChart
variable {I J : Type} (K : Type) [Field K] (a : I) (b : J)
  [DecidableEq I] [DecidableEq J]

/- Symmetric projective embedding, Segre chart overlap. The spectrum map
   from JMHeightClosed pulls the pivot open back to the intersection from
   JPHeightBasic. The two inclusions supply the restrictions for gluing. -/
theorem chartSpec_preimage_coord (i : I) (j : J) :
    chartSpec K a b ⁻¹ᵁ (PrimeSpectrum.basicOpen (chartCoord K a b i j)) =
      PrimeSpectrum.basicOpen (chartMap K a b (chartCoord K a b i j)) := by
  rfl

theorem chartSpec_preimage_overlap (i : I) (j : J) :
    chartSpec K a b ⁻¹ᵁ (PrimeSpectrum.basicOpen (chartCoord K a b i j)) =
      PrimeSpectrum.basicOpen (chartMap K a b (chartCoord K a b i b)) ⊓
      PrimeSpectrum.basicOpen (chartMap K a b (chartCoord K a b a j)) := by
  rw [chartSpec_preimage_coord, segreBasicOpen_inter]

theorem chartSpec_overlap_restrictions (i : I) (j : J) :
    (chartSpec K a b ⁻¹ᵁ (PrimeSpectrum.basicOpen (chartCoord K a b i j)) ≤
      PrimeSpectrum.basicOpen (chartMap K a b (chartCoord K a b i b))) ∧
    (chartSpec K a b ⁻¹ᵁ (PrimeSpectrum.basicOpen (chartCoord K a b i j)) ≤
      PrimeSpectrum.basicOpen (chartMap K a b (chartCoord K a b a j))) := by
  rw [chartSpec_preimage_overlap]
  exact ⟨inf_le_left, inf_le_right⟩

#print axioms chartSpec_preimage_overlap
end Q484.Height.SegreChart
