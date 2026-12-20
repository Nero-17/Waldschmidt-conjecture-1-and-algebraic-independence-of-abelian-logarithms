import Mathlib.RingTheory.DividedPowerAlgebra.Init

namespace Q484.CrystalFull
open DividedPowerAlgebra

theorem transportFreeSpan (U : Type*) [CommRing U] :
    Submodule.span U (Set.range fun n : ℕ => dp U n (1 : U)) = ⊤ := by
  let S := Submodule.span U (Set.range fun n : ℕ => dp U n (1 : U))
  have gen (n : ℕ) : dp U n (1 : U) ∈ S := Submodule.subset_span ⟨n,rfl⟩
  apply top_unique
  intro f htop
  clear htop
  change f ∈ S
  induction f using DividedPowerAlgebra.induction_on with
  | C a =>
    have h := S.smul_mem a (gen 0)
    simpa only [dp_zero,Algebra.smul_def,mul_one] using h
  | add f g hf hg => exact S.add_mem hf hg
  | dp f n m hf =>
    have e : dp U n m = m ^ n • dp U n (1 : U) := by
      simpa only [smul_eq_mul,mul_one] using
        (dp_smul (R := U) (r := m) (n := n) (m := (1 : U)))
    rw [e,mul_smul_comm]
    apply S.smul_mem
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k,rfl⟩ := hx
      rw [dp_mul]
      exact S.toAddSubmonoid.nsmul_mem (gen _) _
    | zero => rw [zero_mul]; exact S.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact S.add_mem hx hy
    | smul a x _ hx => rw [smul_mul_assoc]; exact S.smul_mem a hx

#print axioms transportFreeSpan
end Q484.CrystalFull
