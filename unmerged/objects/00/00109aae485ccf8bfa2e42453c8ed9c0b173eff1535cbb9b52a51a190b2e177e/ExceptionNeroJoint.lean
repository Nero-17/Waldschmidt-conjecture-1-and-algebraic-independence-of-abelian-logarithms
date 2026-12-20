import Q484.Crystal.ExceptionNeroSlots
import Q484.Crystal.ExceptionNeroMulti
import Q484.Crystal.ExceptionFourMultiplicityLift

namespace Q484.Crystal
open Q484.CrystalFull MvPolynomial Module
open scoped Matrix
noncomputable section
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

def exceptionNeroBlock (P : ι → Matrix (Fin 5) (Fin 5) K) :
    ((ι → Fin 5) → K) →ₗ[K] ((ι → Fin 5) → K) :=
  (Matrix.of (fun a b : ι → Fin 5 => ∏ i, P i (a i) (b i))).mulVecLin

theorem exceptionNeroJoint [CharZero K] (s : ι → K) (hs : ∀ i, (s i)^2 = -3) (r : ι → ℕ) :
    ∃ P : ι → Matrix (Fin 5) (Fin 5) K,
      (∀ e : ι,
    ∃ z : Fin 4 × Fin 3 → ℤ,
      let v := fun i => (3 : K)^(r e+1) * (z i : K)
      let T := fourCayleyFrames (s e) v
      let p := fun i => (T i 0 0, T i 0 1)
      let q := fun i => (T i 1 0, T i 1 1)
      P e = (exceptionFourMatrix p q).transpose ∧ fourCayleyValid v ∧ (∀ i, (T i).det = 1) ∧
      aeval (entries T) (exceptionFourPolynomial K) ≠ 0 ∧
      (exceptionFourMatrix p q).det ≠ 0 ∧
      (∀ i, ∃ m a b c d : ℤ, 0 < m ∧ ¬ (3 : ℤ) ∣ m ∧
        (3 : ℤ)^(r e+1) ∣ m-1 ∧ (3 : ℤ)^(r e+1) ∣ a-1 ∧
        (3 : ℤ)^(r e+1) ∣ b ∧ (3 : ℤ)^(r e+1) ∣ c ∧ (3 : ℤ)^(r e+1) ∣ d ∧
        a^2 + 3*b^2 + c^2 + 3*d^2 = m^2 ∧
        (m : K) • T i =
          !![(a:K)+s e*(b:K), (c:K)+s e*(d:K); -(c:K)+s e*(d:K), (a:K)-s e*(b:K)]) ∧
      ∀ (R : Type) [CommRing R] [Algebra K R] (x y : R) (n : ℕ), Even n →
        Submodule.span K {w : R | ∃ a b : ℕ, a+b=n ∧ x^a*y^b=w} ≤
          Submodule.span K (exceptionFourWords (Set.range (exceptionFourProducts x y p q))
            (exceptionFourWords (Set.range (exceptionFourFinitePairs K x y)) {1}
              (n%4/2)) (n/4))) ∧
      ∀ {C J T : Type} [Nonempty C] (v : C → J → (ι → Fin 5) → K)
        (_ : C × Fin (finrank K (LinearMap.ker (exceptionNeroBlock P))) ↪ T),
      ∃ (x : C → J → (ι → Fin 5) → K) (u : C → T → (ι → Fin 5) → K),
        (∀ a j, exceptionNeroBlock P (x a j) = v a j) ∧
        (∀ a t, exceptionNeroBlock P (u a t) = 0) ∧
        LinearMap.ker (exceptionNeroBlock P) ≤
          Submodule.span K (Set.range fun z : C × T => u z.1 z.2) := by
  obtain ⟨P, _, _, _, hd, hz⟩ := exceptionNeroSlots s hs r
  refine ⟨P, hz, ?_⟩
  intro C J T _ v slot
  refine exceptionFourMultiplicityLift (exceptionNeroBlock P) v ?_ slot
  intro a j
  obtain ⟨x,hx⟩ := exceptionNeroMulti P hd (v a j)
  exact ⟨x, funext hx⟩

#print axioms exceptionNeroJoint
end
end Q484.Crystal
