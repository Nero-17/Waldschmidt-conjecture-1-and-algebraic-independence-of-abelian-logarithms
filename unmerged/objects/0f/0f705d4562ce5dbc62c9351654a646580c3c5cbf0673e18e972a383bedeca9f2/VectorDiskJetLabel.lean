import Q484.HeightFull.VectorDiskLabel
import Q484.CrystalFull.JetLabelLift

namespace Q484.HeightDisk
open Q484.Height Q484.CrystalFull
variable {G E V D : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup D] (π : E →+ G) (surj : Function.Surjective π) (ker : π.ker ≃+ V)
    (N : ℕ) (pos : 0 < N) (e : killedBy N G ≃+ killedBy N D)

theorem vectorDiskJetLabel (T : D) :
    π (jetLabelPoint (vectorDiskLabel π surj ker N pos e) T) = jetLabelPoint e T := by
  by_cases ht : N • T = 0
  · rw [jetLabelPoint_val _ T ht,jetLabelPoint_val e T ht]
    exact vectorDiskLabel_symm π surj ker N pos e ⟨T,ht⟩
  · simp [jetLabelPoint,ht]

theorem vectorDiskJetLabel_unique (T : D) (ht : N • T = 0) (R : E) (hr : N • R = 0) :
    π R = jetLabelPoint e T ↔ R = jetLabelPoint (vectorDiskLabel π surj ker N pos e) T := by
  rw [jetLabelPoint_val e T ht,jetLabelPoint_val _ T ht]
  exact vectorDiskLabel_unique π surj ker N pos e ⟨T,ht⟩ R hr

#print axioms vectorDiskJetLabel
#print axioms vectorDiskJetLabel_unique
end Q484.HeightDisk
