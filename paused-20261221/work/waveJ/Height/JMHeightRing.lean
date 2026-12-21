import JLHeightRing

namespace Q484.Height.SegreChart

open MvPolynomial

variable {I J : Type} (K : Type) [Field K] (a : I) (b : J)
  [DecidableEq I] [DecidableEq J]

noncomputable def chartCoord (i : I) (j : J) : MvPolynomial {ij : I × J // ij ≠ (a,b)} K :=
  if h : (i,j) = (a,b) then 1 else X ⟨(i,j),h⟩

theorem chartMap_coord (i : I) (j : J) :
    chartMap K a b (chartCoord K a b i j) =
      (if hi : i = a then 1 else X (Sum.inl ⟨i,hi⟩)) *
      (if hj : j = b then 1 else X (Sum.inr ⟨j,hj⟩)) := by
  by_cases h : (i,j) = (a,b)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp [chartCoord]
  · simp only [chartCoord, dif_neg h, chartMap, aeval_X]

theorem chartMap_overlap (i c : I) (j d : J) :
    chartMap K a b (chartCoord K a b i j * chartCoord K a b c d) =
      chartMap K a b (chartCoord K a b i d * chartCoord K a b c j) := by
  simp only [map_mul, chartMap_coord]
  ring

#print axioms chartMap_overlap
end Q484.Height.SegreChart
