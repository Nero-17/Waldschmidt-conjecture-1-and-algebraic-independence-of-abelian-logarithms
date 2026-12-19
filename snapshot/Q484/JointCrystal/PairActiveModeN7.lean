import Q484.CompareFull.ExpandAlphabet
import Q484.Arch.Uniform

namespace Q484.JointCrystal
open Q484.CompareFull Q484.Smooth Q484.Stopping Q484.Arch
open scoped Classical

theorem pairBoundedModeN7 {d m L : ℕ} (hm : m ≤ L) (u : BoundedFrequency d m) :
    u.val ∈ retainedModes d L := by
  refine retainedModes_mem.mpr fun j => ?_
  rw [← Int.natCast_natAbs]
  exact_mod_cast (u.property j).trans hm

theorem pairNegBoundedModeN7 {d m L : ℕ} (hm : m ≤ L) (u : BoundedFrequency d m) :
    -u.val ∈ retainedModes d L := by
  refine retainedModes_mem.mpr fun j => ?_
  simpa only [Pi.neg_apply, abs_neg] using (retainedModes_mem.mp (pairBoundedModeN7 hm u) j)

theorem pairZeroModeN7 (d L : ℕ) : (0 : Fin d → ℤ) ∈ retainedModes d L := by
  exact retainedModes_mem.mpr fun j => by simp

theorem pairActiveModeN7 {k d slots m L : ℕ} {β : Type} [Fintype β] [DecidableEq β]
    (idx : Fin slots ≃ Fin k × β × Fin d) (p : Fin k → β × Fin d) (z : Fin k → ℤ)
    (hz : ∀ a, (z a).natAbs ≤ m) (hm : m ≤ L) (r : Fin k × β) :
    (fun j => activeShift (activeEmbedding idx p) z (idx.symm (r.1,r.2,j))) ∈
      retainedModes d L := by
  have he : (activeFrequency (m := m) idx p z r).val =
      fun j => activeShift (activeEmbedding idx p) z (idx.symm (r.1,r.2,j)) :=
    funext (activeFrequency_val idx p z hz r)
  rw [← he]
  exact pairBoundedModeN7 hm _

#print axioms pairActiveModeN7
end Q484.JointCrystal
