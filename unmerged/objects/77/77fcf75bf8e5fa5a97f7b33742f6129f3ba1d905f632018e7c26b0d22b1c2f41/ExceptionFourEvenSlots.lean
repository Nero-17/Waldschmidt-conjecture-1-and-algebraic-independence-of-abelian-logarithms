import Q484.Crystal.ExceptionFourEven
import Q484.Crystal.ExceptionFourSpan

namespace Q484.Crystal
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

/-- One plus row and one minus row, each from an independently chosen SL₂ pair. -/
def exceptionFourPairs (K : Type) [Field K] [Algebra K R] (x y : R) : Set R :=
  {z | ∃ p q r s : K × K,
    p.1*q.2-p.2*q.1=1 ∧ r.1*s.2-r.2*s.1=1 ∧
    exceptionFourLinear x y p * exceptionFourLinear x y s = z}

theorem exceptionFourPairSpan (K : Type) [Field K] [Algebra K R]
    (x y : R) (a b : ℕ) (h : a+b=2) :
    x^a*y^b ∈ Submodule.span K (exceptionFourPairs K x y) := by
  apply Submodule.subset_span
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl | rfl | rfl
  · have hb : b=2 := by omega
    refine ⟨(0,1),(-1,0),(1,0),(0,1),?_,?_,?_⟩ <;>
      simp [exceptionFourLinear,hb,pow_two]
  · have hb : b=1 := by omega
    refine ⟨(1,0),(0,1),(1,0),(0,1),?_,?_,?_⟩ <;>
      simp [exceptionFourLinear,hb]
  · have hb : b=0 := by omega
    refine ⟨(1,0),(0,1),(0,-1),(1,0),?_,?_,?_⟩ <;>
      simp [exceptionFourLinear,hb,pow_two]

theorem exceptionFourEvenSlots (x y : R) (p q : Fin 4 → K × K)
    (h : (exceptionFourMatrix p q).det ≠ 0) (n : ℕ) (hn : Even n) :
    Submodule.span K {z : R | ∃ a b : ℕ, a+b=n ∧ x^a*y^b=z} ≤
      Submodule.span K (exceptionFourWords (Set.range (exceptionFourProducts x y p q))
        (exceptionFourWords (exceptionFourPairs K x y) {1} (n%4/2)) (n/4)) :=
  exceptionFourEvenHomogeneous x y _ _ (exceptionFourSpan x y p q h)
    (exceptionFourPairSpan K x y) n hn

#print axioms exceptionFourPairSpan
#print axioms exceptionFourEvenSlots
end Q484.Crystal
