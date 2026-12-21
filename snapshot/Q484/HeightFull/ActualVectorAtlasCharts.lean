import Q484.HeightFull.ActualVectorAtlasTotal
import Q484.HeightFull.PicTotalAffine

namespace Q484.HeightFull.ActualVectorAtlas
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {S : Scheme.{0}} (U V : S.Opens)
local notation "I₀" => (U ⊓ V : S.Opens)
local notation "p₁" => (𝔸(Unit; U.toScheme) ↘ U.toScheme)
local notation "p₂" => (𝔸(Unit; V.toScheme) ↘ V.toScheme)

theorem second_range (d : Γ((I₀).toScheme,⊤)) (x : 𝔸(Unit; V.toScheme))
    (h : (p₂ ≫ V.ι) x ∈ Set.range U.ι) : x ∈ Set.range (second U V d) := by
  rw [Scheme.Opens.range_ι] at h
  let q : (I₀).toScheme := ⟨(p₂ x).val,h,(p₂ x).property⟩
  let f := S.homOfLE (show I₀ ≤ V from inf_le_right)
  have he : p₂ x = f q := by
    apply Subtype.ext
    change (p₂ x).val = (f ≫ V.ι) q
    unfold f
    rw [Scheme.homOfLE_ι]
    rfl
  obtain ⟨y,hy,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := p₂) (g := f) x q he
  have sq := isPullback_map (n := Unit) f
  refine ⟨(move d).inv (sq.isoPullback.inv y), ?_⟩
  change ((move d).inv ≫ (move d).hom ≫ AffineSpace.map Unit f) (sq.isoPullback.inv y) = x
  rw [Iso.inv_hom_id_assoc]
  change (sq.isoPullback.inv ≫ AffineSpace.map Unit f) y = x
  rw [IsPullback.isoPullback_inv_fst, hy]

theorem charts (d : Γ((I₀).toScheme,⊤)) :
    ∃ (T : Scheme.{0}) (π : T ⟶ S) (i : 𝔸(Unit; U.toScheme) ⟶ T)
      (j : 𝔸(Unit; V.toScheme) ⟶ T),
      IsPullback p₁ i U.ι π ∧ IsPullback p₂ j V.ι π ∧
      picGeoGlueFirst U V ≫ i = second U V d ≫ j := by
  obtain ⟨T,π,i,j,hi,hj,ei,ej,e,cover⟩ := total U V d
  letI := hi
  letI := hj
  refine ⟨T,π,i,j,?_,?_,e⟩
  · apply IsOpenImmersion.isPullback _ _ _ _ ei
    ext x
    change π x ∈ Set.range U.ι ↔ x ∈ Set.range i
    constructor
    · rcases cover x with h | ⟨y,rfl⟩
      · exact fun _ => h
      rw [← Scheme.Hom.comp_apply,ej]
      intro h
      obtain ⟨z,rfl⟩ := second_range U V d y h
      refine ⟨picGeoGlueFirst U V z,?_⟩
      exact congrArg (fun a : 𝔸(Unit; (I₀).toScheme) ⟶ T => a z) e
    · rintro ⟨y,rfl⟩
      exact ⟨p₁ y,congrArg (fun a : 𝔸(Unit; U.toScheme) ⟶ S => a y) ei.symm⟩
  · apply IsOpenImmersion.isPullback _ _ _ _ ej
    ext x
    change π x ∈ Set.range V.ι ↔ x ∈ Set.range j
    constructor
    · rcases cover x with ⟨y,rfl⟩ | h
      · rw [← Scheme.Hom.comp_apply,ei]
        intro h
        obtain ⟨z,rfl⟩ := picTotalAffineOverlap U V y h
        refine ⟨second U V d z,?_⟩
        exact congrArg (fun a : 𝔸(Unit; (I₀).toScheme) ⟶ T => a z) e.symm
      exact fun _ => h
    · rintro ⟨y,rfl⟩
      exact ⟨p₂ y,congrArg (fun a : 𝔸(Unit; V.toScheme) ⟶ S => a y) ej.symm⟩

#print axioms charts
end
end Q484.HeightFull.ActualVectorAtlas
