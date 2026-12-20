import Q484.Crystal.ExceptionFourRationalSlots
import Q484.Crystal.ExceptionFourCayleyIntegral
import Q484.Crystal.ExceptionFourEvenFinite

namespace Q484.Crystal
open Q484.CrystalFull MvPolynomial
variable {K : Type} [Field K] [CharZero K]

/-- One integral four-slot choice works for every even degree. The final
two-slot block, when present, uses the three fixed CM pairs. -/
theorem exceptionFourIntegralSlots (s : K) (hs : s^2 = -3) (r : ℕ) :
    ∃ z : Fin 4 × Fin 3 → ℤ,
      let v := fun i => (3 : K)^(r+1) * (z i : K)
      let T := fourCayleyFrames s v
      let p := fun i => (T i 0 0, T i 0 1)
      let q := fun i => (T i 1 0, T i 1 1)
      fourCayleyValid v ∧ (∀ i, (T i).det = 1) ∧
      aeval (entries T) (exceptionFourPolynomial K) ≠ 0 ∧
      (exceptionFourMatrix p q).det ≠ 0 ∧
      (∀ i, ∃ m a b c d : ℤ, 0 < m ∧ ¬ (3 : ℤ) ∣ m ∧
        (3 : ℤ)^(r+1) ∣ m-1 ∧ (3 : ℤ)^(r+1) ∣ a-1 ∧
        (3 : ℤ)^(r+1) ∣ b ∧ (3 : ℤ)^(r+1) ∣ c ∧ (3 : ℤ)^(r+1) ∣ d ∧
        a^2 + 3*b^2 + c^2 + 3*d^2 = m^2 ∧
        (m : K) • T i =
          !![(a:K)+s*(b:K), (c:K)+s*(d:K); -(c:K)+s*(d:K), (a:K)-s*(b:K)]) ∧
      ∀ (R : Type) [CommRing R] [Algebra K R] (x y : R) (n : ℕ), Even n →
        Submodule.span K {w : R | ∃ a b : ℕ, a+b=n ∧ x^a*y^b=w} ≤
          Submodule.span K (exceptionFourWords (Set.range (exceptionFourProducts x y p q))
            (exceptionFourWords (Set.range (exceptionFourFinitePairs K x y)) {1}
              (n%4/2)) (n/4)) := by
  have slots := exceptionFourRationalSlots s hs (3^(r+1)) (by positivity)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at slots
  obtain ⟨z,hv,ht,hp,_⟩ := slots
  refine ⟨z,hv,ht,?_,hp,?_,?_⟩
  · rw [exceptionFourEval]
    exact hp
  · intro i
    have g := fourCayleyIntegral s (3^(r+1)) (fun j => z (i,j))
    simp only [Nat.cast_pow,Nat.cast_ofNat,Int.natCast_pow,Int.natCast_ofNat] at g
    obtain ⟨m,a,b,c,d,hm,h1,h2,h3,h4,h5,hn,he⟩ := g
    exact ⟨m,a,b,c,d,hm,fourCayleyPrime m r h1,h1,h2,h3,h4,h5,hn,he⟩
  · intro R _ _ x y n hn
    exact exceptionFourEvenFinite x y _ _ hp n hn

#print axioms exceptionFourIntegralSlots
end Q484.Crystal
