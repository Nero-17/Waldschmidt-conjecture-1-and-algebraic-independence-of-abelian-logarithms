import Q484.Crystal.ExceptionFourEven
import Q484.Crystal.ExceptionFourSpan

namespace Q484.Crystal
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

/-- The three actual pairs (J,I), (I,I), (I,-J) in CM coordinates. -/
def exceptionFourFinitePairs (K : Type) [Field K] [Algebra K R] (x y : R) : Fin 3 → R :=
  let I : (K × K) × (K × K) := ((1,0),(0,1))
  let J : (K × K) × (K × K) := ((0,1),(-1,0))
  let negJ : (K × K) × (K × K) := ((0,-1),(1,0))
  let pairs := ![(J,I),(I,I),(I,negJ)]
  fun i => exceptionFourLinear x y (pairs i).1.1 * exceptionFourLinear x y (pairs i).2.2

theorem exceptionFourFinitePairSpan (K : Type) [Field K] [Algebra K R]
    (x y : R) (a b : ℕ) (h : a+b=2) :
    x^a*y^b ∈ Submodule.span K (Set.range (exceptionFourFinitePairs K x y)) := by
  apply Submodule.subset_span
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl | rfl | rfl
  · have hb : b=2 := by omega
    exact ⟨0,by simp [exceptionFourFinitePairs,exceptionFourLinear,hb,pow_two]⟩
  · have hb : b=1 := by omega
    exact ⟨1,by simp [exceptionFourFinitePairs,exceptionFourLinear,hb]⟩
  · have hb : b=0 := by omega
    exact ⟨2,by simp [exceptionFourFinitePairs,exceptionFourLinear,hb,pow_two]⟩

theorem exceptionFourEvenFinite (x y : R) (p q : Fin 4 → K × K)
    (h : (exceptionFourMatrix p q).det ≠ 0) (n : ℕ) (hn : Even n) :
    Submodule.span K {z : R | ∃ a b : ℕ, a+b=n ∧ x^a*y^b=z} ≤
      Submodule.span K (exceptionFourWords (Set.range (exceptionFourProducts x y p q))
        (exceptionFourWords (Set.range (exceptionFourFinitePairs K x y)) {1} (n%4/2)) (n/4)) :=
  exceptionFourEvenHomogeneous x y _ _ (exceptionFourSpan x y p q h)
    (exceptionFourFinitePairSpan K x y) n hn

theorem exceptionFourCubicPair (x y : R) (p q : Fin 4 → K × K)
    (h : (exceptionFourMatrix p q).det ≠ 0) (C : R)
    (hc : C ∈ Submodule.span K {z : R | ∃ a b : ℕ, a+b=3 ∧ x^a*y^b=z}) :
    C*x ∈ Submodule.span K (Set.range (exceptionFourProducts x y p q)) ∧
    C*y ∈ Submodule.span K (Set.range (exceptionFourProducts x y p q)) := by
  induction hc using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,b,hab,rfl⟩ := hz
    constructor
    · rw [mul_right_comm, ← pow_succ]
      exact exceptionFourSpan x y p q h _ _ (by omega)
    · rw [mul_assoc, ← pow_succ]
      exact exceptionFourSpan x y p q h _ _ (by omega)
  | zero => simp
  | add a b _ _ ha hb =>
    rw [add_mul,add_mul]
    exact ⟨Submodule.add_mem _ ha.1 hb.1,Submodule.add_mem _ ha.2 hb.2⟩
  | smul c a _ ha =>
    rw [smul_mul_assoc,smul_mul_assoc]
    exact ⟨Submodule.smul_mem _ c ha.1,Submodule.smul_mem _ c ha.2⟩

#print axioms exceptionFourEvenFinite
#print axioms exceptionFourCubicPair
end Q484.Crystal
