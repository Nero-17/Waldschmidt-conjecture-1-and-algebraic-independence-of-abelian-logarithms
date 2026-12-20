import Q484.CrystalFull.JetTorsionFlow
import Q484.CrystalFull.JetTorsionAvoid

namespace Q484.CrystalFull

variable {G F K : Type*} [AddCommGroup G] [Field F] [Field K] [CharZero K] [Algebra F K]

theorem jetTorsionCycleDouble {m n : ℕ} (hm : Odd m) (hc : Nat.Coprime m n)
    {T S : G} (hT : n • T = 0) (hS : m • S = 0) (hs : S ≠ 0) (j : ℕ) :
    (2 : ℕ) • (S + j • T) ≠ 0 := by
  have hs₂ : (2 : ℕ) • S ≠ 0 := by
    intro hz
    obtain ⟨k,hk⟩ := hm
    rw [hk, add_smul, mul_comm 2 k, mul_smul, hz, smul_zero, zero_add, one_smul] at hS
    exact hs hS
  have ht : n • ((2 : ℕ) • T) = 0 := by rw [smul_comm, hT, smul_zero]
  have hu : m • ((2 : ℕ) • S) = 0 := by rw [smul_comm, hS, smul_zero]
  rw [smul_add, smul_comm (2 : ℕ) j T]
  exact (jetTorsionAvoid ht hu hs₂ hc j).1

theorem jetTorsionCycle (D : Derivation F K K) (A B α β : K)
    (smooth : A^3 - 27*B^2 ≠ 0)
    (dA : D A = -4*α*A - 6*β*B) (dB : D B = -6*α*B - β*A^2/3)
    (P : G → JetPoint K)
    (curve : ∀ U, U ≠ 0 → (P U).y^2 = 4*(P U).x^3-A*(P U).x-B)
    (chord : ∀ U V, U ≠ 0 → V ≠ 0 → U ≠ V → U ≠ -V →
      ∃ a, JetChord (P U) (P V) (P (U+V)) a)
    (nz : ∀ U, (2 : ℕ) • U ≠ 0 → (P U).y ≠ 0)
    (n m : ℕ) (hn : 0 < n) (hm : Odd m) (hc : Nat.Coprime m n)
    (T S : G) (hT : n • T = 0) (hS : m • S = 0) (ht : T ≠ 0) (hs : S ≠ 0) :
    D (P T).x = β*(P T).y*(P T).b-2*β*(P T).x^2-2*α*(P T).x+A*β/3 ∧
    D (P T).y = β*(6*(P T).x^2-A/2)*(P T).b-(3*α+3*β*(P T).x)*(P T).y ∧
    D (P T).b = (β*(P T).x-α)*(P T).b-β*(P T).y/2 := by
  refine jetTorsionFlow D A B α β smooth dA dB (P T) (curve T ht) n hn
    (fun j => P (S + j • T)) (fun j => curve _ (jetTorsionAvoid hT hS hs hc j).1) ?_ ?_ ?_
  · simp only [hT, zero_smul]
  · intro j _
    obtain ⟨hu,he,ho⟩ := jetTorsionAvoid hT hS hs hc j
    simpa only [add_smul, one_smul, add_assoc] using chord _ _ hu ht he ho
  · intro j _
    exact nz _ (jetTorsionCycleDouble hm hc hT hS hs (j+1))

end Q484.CrystalFull
