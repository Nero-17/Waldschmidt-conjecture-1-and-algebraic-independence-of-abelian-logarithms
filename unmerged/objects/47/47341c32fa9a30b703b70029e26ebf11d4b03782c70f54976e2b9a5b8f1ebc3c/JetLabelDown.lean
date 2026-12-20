import Q484.CrystalFull.JetLabelRestrict

namespace Q484.CrystalFull
open Q484.Height
noncomputable section

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {L n : ℕ}
    (e : killedBy L G ≃+ killedBy L H) (dvd : n ∣ L)

def jetLabelDownHom : killedBy n G →+ killedBy n H where
  toFun P := ⟨(e ⟨P.val,jetLabelMultiple dvd P.property⟩).val,by
    let Q : killedBy L G := ⟨P.val,jetLabelMultiple dvd P.property⟩
    have hz : n • Q = 0 := Subtype.ext P.property
    have h : n • e Q = 0 := by rw [← map_nsmul,hz,map_zero]
    exact congrArg (fun t : killedBy L H => t.val) h⟩
  map_zero' := Subtype.ext (congrArg (fun t : killedBy L H => t.val) (map_zero e))
  map_add' P Q := Subtype.ext (congrArg (fun t : killedBy L H => t.val)
    (map_add e ⟨P.val,jetLabelMultiple dvd P.property⟩ ⟨Q.val,jetLabelMultiple dvd Q.property⟩))

def jetLabelDown : killedBy n G ≃+ killedBy n H where
  toFun := jetLabelDownHom e dvd
  invFun := jetLabelDownHom e.symm dvd
  left_inv P := Subtype.ext (congrArg (fun t : killedBy L G => t.val)
    (e.symm_apply_apply ⟨P.val,jetLabelMultiple dvd P.property⟩))
  right_inv P := Subtype.ext (congrArg (fun t : killedBy L H => t.val)
    (e.apply_symm_apply ⟨P.val,jetLabelMultiple dvd P.property⟩))
  map_add' := (jetLabelDownHom e dvd).map_add

theorem jetLabelDown_spec {r : G → H} (he : ∀ P, (e P).val = r P.val)
    (P : killedBy n G) : (jetLabelDown e dvd P).val = r P.val :=
  he ⟨P.val,jetLabelMultiple dvd P.property⟩

end
end Q484.CrystalFull

