import JMHeightRing

namespace Q484.Height.SegreChart
open MvPolynomial PrimeSpectrum

variable {I J : Type} (K : Type) [Field K]

theorem standardOpen_complement :
    (⋃ i : I, (basicOpen (X i : MvPolynomial I K) : Set (PrimeSpectrum (MvPolynomial I K))))ᶜ =
      {p : PrimeSpectrum (MvPolynomial I K) |
        Ideal.span (Set.range (X : I → MvPolynomial I K)) ≤ p.asIdeal} := by
  classical
  ext p
  simp only [Set.mem_compl_iff, Set.mem_iUnion, mem_basicOpen, not_exists,
    not_not, Set.mem_setOf_eq, Ideal.span_le]
  constructor
  · intro h f hf
    obtain ⟨i,rfl⟩ := hf
    exact Classical.byContradiction (fun hn => h i hn)
  · intro h i
    exact fun hn => hn (h (Set.mem_range_self i))

variable (a : I) (b : J) [DecidableEq I] [DecidableEq J]

theorem segreBasicOpen_inter (i : I) (j : J) :
    basicOpen (chartMap K a b (chartCoord K a b i j)) =
      basicOpen (chartMap K a b (chartCoord K a b i b)) ⊓
      basicOpen (chartMap K a b (chartCoord K a b a j)) := by
  rw [← basicOpen_mul, ← map_mul, ← chartMap_overlap K a b i a j b]
  simp [chartCoord]

#print axioms standardOpen_complement
#print axioms segreBasicOpen_inter
end Q484.Height.SegreChart
