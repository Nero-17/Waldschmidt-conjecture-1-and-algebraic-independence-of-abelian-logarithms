import Q484.HeightFull.VectorDiskLift
namespace Q484.HeightDisk
open Q484.Height
variable {G E V D : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup D] (π : E →+ G) (surj : Function.Surjective π) (ker : π.ker ≃+ V)
    (N : ℕ) (pos : 0 < N) (e : killedBy N G ≃+ killedBy N D)

include surj ker pos in
theorem vectorDiskProjection : Function.Bijective (torsionProjection N π) := by
  constructor
  · intro R S eq
    obtain ⟨_,_,uniq⟩ := vectorDiskLift π surj ker N pos _ (torsionProjection N π S).property
    exact Subtype.ext ((uniq R.val ⟨congrArg Subtype.val eq,R.property⟩).trans
      (uniq S.val ⟨rfl,S.property⟩).symm)
  · intro T
    obtain ⟨R,⟨h,t⟩,_⟩ := vectorDiskLift π surj ker N pos T.val T.property
    exact ⟨⟨R,t⟩,Subtype.ext h⟩

noncomputable def vectorDiskLabel : killedBy N E ≃+ killedBy N D :=
  (AddEquiv.ofBijective (torsionProjection N π) (vectorDiskProjection π surj ker N pos)).trans e

theorem vectorDiskLabel_apply (R : killedBy N E) :
    vectorDiskLabel π surj ker N pos e R = e (torsionProjection N π R) := rfl

theorem vectorDiskLabel_symm (T : killedBy N D) :
    π ((vectorDiskLabel π surj ker N pos e).symm T).val = (e.symm T).val := by
  have eq := (vectorDiskLabel π surj ker N pos e).apply_symm_apply T
  rw [vectorDiskLabel_apply] at eq
  exact congrArg Subtype.val (e.injective (eq.trans (e.apply_symm_apply T).symm))

theorem vectorDiskLabel_unique (T : killedBy N D) (R : E) (ht : N • R = 0) :
    π R = (e.symm T).val ↔ R = ((vectorDiskLabel π surj ker N pos e).symm T).val := by
  constructor
  · intro h
    apply congrArg Subtype.val (α := killedBy N E) (a₁ := ⟨R,ht⟩)
    exact (vectorDiskProjection π surj ker N pos).1
      (Subtype.ext (h.trans (vectorDiskLabel_symm π surj ker N pos e T).symm))
  · intro h
    rw [h,vectorDiskLabel_symm]
#print axioms vectorDiskLabel
#print axioms vectorDiskLabel_symm
#print axioms vectorDiskLabel_unique
end Q484.HeightDisk
