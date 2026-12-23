import Mathlib

namespace Q484.N17AdditionRootForward

theorem uniqueRootTuple {G K ι : Type*} [AddCommGroup G] [Field K]
    (H : G → ι → K) (c : G → G → ι → K)
    (hzero : ∀ i, H 0 i = 1) (hne : ∀ x i, H x i ≠ 0)
    (hadd : ∀ x y i, H (x + y) i = H x i * H y i * c x y i)
    (T : G) (N : ℕ) (hT : N • T = 0)
    (lift : ℕ → ι → K) (hz : ∀ i, lift 0 i = 1)
    (hs : ∀ n i, lift (n + 1) i = lift n i * lift 1 i * c (n • T) T i)
    (hN : ∀ i, lift N i = 1) :
    ∃! ζ : ι → K, (∀ i, ζ i ^ N = 1) ∧
      (∀ i, ζ i = lift 1 i / H T i) ∧
      (∀ n : ℕ, ∀ i, lift n i = H (n • T) i * ζ i ^ n) ∧
      (∀ (v : G) (a : ι → K) i,
        lift 1 i * (a i * H v i) * c T v i = ζ i * a i * H (T + v) i) := by
  let ζ : ι → K := fun i => lift 1 i / H T i
  have h1 (i : ι) : lift 1 i = ζ i * H T i := (div_mul_cancel₀ _ (hne T i)).symm
  have hpow (n : ℕ) (i : ι) : lift n i = H (n • T) i * ζ i ^ n := by
    induction n with
    | zero => simp [hz, hzero]
    | succ n ih =>
      rw [hs n i, ih, h1 i, succ_nsmul, hadd, pow_succ]
      ring
  refine ⟨ζ, ⟨?_, fun i => rfl, hpow, ?_⟩, ?_⟩
  · intro i
    have h := hpow N i
    rw [hN, hT, hzero, one_mul] at h
    exact h.symm
  · intro v a i
    rw [h1, hadd]
    ring
  · intro η hη
    exact funext hη.2.1

#print axioms uniqueRootTuple
end Q484.N17AdditionRootForward
