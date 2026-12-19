import Q484.CrystalFull.JetLabelReduction

namespace Q484.CrystalFull
open Q484.Height
noncomputable section

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {N : ℕ}
    (e : killedBy N G ≃+ killedBy N H)

def jetLabelLift : killedBy N H →+ G :=
  (killedBy N G).subtype.comp e.symm.toAddMonoidHom

theorem jetLabelLift_inj : Function.Injective (jetLabelLift e) :=
  fun _ _ h => e.symm.injective (Subtype.ext h)

def jetLabelPoint (T : H) : G := by
  classical
  exact if h : N • T = 0 then jetLabelLift e ⟨T,h⟩ else 0

theorem jetLabelPoint_val (T : H) (h : N • T = 0) :
    jetLabelPoint e T = (e.symm ⟨T,h⟩).val := by
  classical
  rw [jetLabelPoint,dif_pos h]
  rfl

theorem jetLabelPoint_spec (r : G →+ H) (he : ∀ P, (e P).val = r P.val)
    (T : H) (h : N • T = 0) :
    N • jetLabelPoint e T = 0 ∧ r (jetLabelPoint e T) = T := by
  rw [jetLabelPoint_val e T h]
  exact ⟨(e.symm ⟨T,h⟩).property,(he _).symm.trans
    (congrArg Subtype.val (e.apply_symm_apply ⟨T,h⟩))⟩

end
end Q484.CrystalFull
