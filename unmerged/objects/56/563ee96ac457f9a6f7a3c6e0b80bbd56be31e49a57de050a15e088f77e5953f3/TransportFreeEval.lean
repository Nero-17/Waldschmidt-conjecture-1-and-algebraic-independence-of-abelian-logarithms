import Mathlib.RingTheory.DividedPowerAlgebra.Init
import Mathlib.RingTheory.AdjoinRoot
namespace Q484.CrystalFull
open Polynomial DividedPowerAlgebra
noncomputable section
variable {U : Type*} [CommRing U] {N : ℕ} {I : Ideal U} (d : DividedPowers I)

def freeEval (x : U) (hx : x ∈ I) : DividedPowerAlgebra U U →ₐ[U] U :=
  DividedPowerAlgebra.lift d (LinearMap.mul U U x) (fun m => I.mul_mem_right m hx)

theorem freeEval_dp (x : U) (hx : x ∈ I) (n : ℕ) :
    freeEval d x hx (dp U n (1 : U)) = d.dpow n x := by
  refine (DividedPowerAlgebra.lift_apply_dp d (g := LinearMap.mul U U x)
    (fun m => I.mul_mem_right m hx) n (1 : U)).trans ?_
  change d.dpow n (x * 1) = _
  rw [mul_one]

variable (pos : 0 < N) (hs : (N : U) = 0)
include pos hs in
theorem freePath_nil : (dp U 1 (1 : U)) ^ N = 0 := by
  rw [← natFactorial_mul_dp_eq]
  obtain ⟨b,hb⟩ := Nat.dvd_factorial pos (le_refl N)
  have h : (N : DividedPowerAlgebra U U) = 0 := by
    simpa using congrArg (algebraMap U (DividedPowerAlgebra U U)) hs
  rw [hb, Nat.cast_mul, h, zero_mul, zero_mul]

def freePath (pos : 0 < N) (hs : (N : U) = 0) :
    AdjoinRoot (X^N : U[X]) →ₐ[U] DividedPowerAlgebra U U :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId U _) (dp U 1 (1 : U))
    (by rw [eval₂_pow, eval₂_X, freePath_nil pos hs])

theorem freePath_root : freePath pos hs (AdjoinRoot.root _) = dp U 1 (1 : U) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem freeEval_path (x : U) (hx : x ∈ I) :
    freeEval d x hx (freePath pos hs (AdjoinRoot.root _)) = x := by
  rw [freePath_root, freeEval_dp, d.dpow_one hx]

#print axioms freeEval_path
end
end Q484.CrystalFull
