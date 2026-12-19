import Q484.CrystalFull.JetLabel
import Q484.Crystal.TraceChangeResidue

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height
noncomputable section

variable {G H Y : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Y]

def jetReductionEquiv (N : ℕ) (r : G →+ H) (onto : Function.Surjective r)
    (div : Function.Bijective (fun z : r.ker => N • z)) :
    killedBy N G ≃+ killedBy N H :=
  vectorTorsionEquiv N r.ker.subtype r Subtype.val_injective onto
    (fun z => ⟨fun h => ⟨⟨z,h⟩,rfl⟩, by rintro ⟨w,rfl⟩; exact w.property⟩) div

def jetMarkEquiv (N : ℕ) (f : H ≃+ Y) : killedBy N H ≃+ killedBy N Y where
  toFun := torsionProjection N f.toAddMonoidHom
  invFun := torsionProjection N f.symm.toAddMonoidHom
  left_inv x := Subtype.ext (f.symm_apply_apply x.val)
  right_inv x := Subtype.ext (f.apply_symm_apply x.val)
  map_add' := (torsionProjection N f.toAddMonoidHom).map_add

variable {K k R : Type} [Field K] [Field k] [CommRing R] [DecidableEq K] [DecidableEq k]
    {N : ℕ} {E : WeierstrassCurve K} {D : WeierstrassCurve k}

theorem jetReductionInj (i : R →+* K) (π : R →+* k)
    (r : E.toAffine.Point →+ D.toAffine.Point) (hr : TracePointResidue i π E D r)
    (integral : ∀ P : E.toAffine.Point, N • P = 0 → P ≠ 0 →
      ∃ x y : R, i x = affineCoords E.toAffine P false ∧ i y = affineCoords E.toAffine P true) :
    Function.Injective (torsionProjection N r) := by
  intro a b h
  have he : r a.val = r b.val := congrArg Subtype.val h
  have hz : r (a.val - b.val) = 0 := by rw [map_sub,he,sub_self]
  have ht : N • (a.val - b.val) = 0 := by
    rw [smul_sub, show N • a.val = 0 from a.property, show N • b.val = 0 from b.property,
      sub_zero]
  apply Subtype.ext
  apply sub_eq_zero.mp
  by_contra hne
  exact ((hr.zero_iff i π _).mp hz).elim hne (fun hh => hh (integral _ ht hne))

def jetReductionOfIntegral (i : R →+* K) (π : R →+* k)
    (r : E.toAffine.Point →+ D.toAffine.Point) (hr : TracePointResidue i π E D r)
    (integral : ∀ P : E.toAffine.Point, N • P = 0 → P ≠ 0 →
      ∃ x y : R, i x = affineCoords E.toAffine P false ∧ i y = affineCoords E.toAffine P true)
    (size : Nat.card (killedBy N E.toAffine.Point) = Nat.card (killedBy N D.toAffine.Point))
    [Finite (killedBy N D.toAffine.Point)] :
    killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point :=
  AddEquiv.ofBijective (torsionProjection N r)
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨jetReductionInj i π r hr integral, size⟩)

end
end Q484.CrystalFull
