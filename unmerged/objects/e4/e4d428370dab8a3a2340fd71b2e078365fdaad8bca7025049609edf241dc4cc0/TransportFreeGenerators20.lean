import Q484.CrystalFull.TransportFreeSpan
import Q484.CrystalFull.TransportFreeEval

namespace Q484.CrystalFull
open DividedPowerAlgebra
noncomputable section
variable {U : Type*} [CommRing U] {I : Ideal U}

def freePDGenerators (_d : DividedPowers I) : Set (DividedPowerAlgebra U U) :=
  (algebraMap U (DividedPowerAlgebra U U)) '' (I : Set U) ∪
    Set.range (fun n : ℕ => dp U (n+1) (1:U))

theorem freePDGenerators_span (d : DividedPowers I) :
    I.comap (freeEval d 0 I.zero_mem).toRingHom = Ideal.span (freePDGenerators d) := by
  let J := Ideal.span (freePDGenerators d)
  let f := freeEval d 0 I.zero_mem
  let c := algebraMap U (DividedPowerAlgebra U U)
  have diff (x : DividedPowerAlgebra U U) : x - c (f x) ∈ J := by
    have hx : x ∈ Submodule.span U (Set.range fun n : ℕ => dp U n (1 : U)) := by
      rw [transportFreeSpan]
      exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n,rfl⟩ := hx
      cases n with
      | zero => simpa only [dp_zero, map_one, sub_self] using J.zero_mem
      | succ n =>
        dsimp only [f]
        rw [freeEval_dp, d.dpow_eval_zero (Nat.succ_ne_zero n), map_zero, sub_zero]
        exact Ideal.subset_span (show _ ∈ freePDGenerators d from Or.inr ⟨n,rfl⟩)
    | zero => rw [map_zero, map_zero, sub_self]; exact J.zero_mem
    | add x y _ _ hx hy =>
      rw [map_add, map_add, add_sub_add_comm]
      exact J.add_mem hx hy
    | smul a x _ hx =>
      rw [Algebra.smul_def, map_mul, f.commutes, Algebra.algebraMap_self_apply, map_mul]
      change c a * x - c a * c (f x) ∈ J
      rw [← mul_sub]
      exact J.mul_mem_left _ hx
  apply le_antisymm
  · intro x hx
    change f x ∈ I at hx
    have h : c (f x) ∈ J :=
      Ideal.subset_span (show _ ∈ freePDGenerators d from Or.inl ⟨f x,hx,rfl⟩)
    simpa only [sub_add_cancel] using J.add_mem (diff x) h
  · apply Ideal.span_le.mpr
    intro x hx
    change f x ∈ I
    rcases hx with ⟨a,ha,rfl⟩ | ⟨n,rfl⟩
    · rw [f.commutes, Algebra.algebraMap_self_apply]
      exact ha
    · dsimp only [f]
      rw [freeEval_dp, d.dpow_eval_zero (Nat.succ_ne_zero n)]
      exact I.zero_mem

#print axioms freePDGenerators_span
end
end Q484.CrystalFull

