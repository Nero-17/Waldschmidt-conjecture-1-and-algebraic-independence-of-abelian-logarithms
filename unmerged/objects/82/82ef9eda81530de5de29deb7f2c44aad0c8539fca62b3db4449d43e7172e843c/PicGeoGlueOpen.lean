import Q484.HeightFull.PicGeoGlue
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme}

theorem picGeoGlueMapOpen {S T : Scheme} (f : S ⟶ T) [IsOpenImmersion f] :
    IsOpenImmersion (AffineSpace.map Unit f) := by
  have sq := isPullback_map (n := Unit) f
  rw [← sq.isoPullback_hom_fst]
  infer_instance

theorem picGeoGlueMapIso {S T : Scheme} (f : S ⟶ T) [IsIso f] :
    IsIso (AffineSpace.map Unit f) := by
  have sq := isPullback_map (n := Unit) f
  rw [← sq.isoPullback_hom_fst]
  infer_instance

def picGeoGlueFirst (U V : X.Opens) :
    𝔸(Unit; (U ⊓ V : X.Opens).toScheme) ⟶ 𝔸(Unit; U.toScheme) :=
  AffineSpace.map Unit (X.homOfLE (show U ⊓ V ≤ U from inf_le_left))

theorem picGeoGlueFirst_open (U V : X.Opens) :
    IsOpenImmersion (picGeoGlueFirst U V) := by
  unfold picGeoGlueFirst
  apply picGeoGlueMapOpen

theorem picGeoGlueFirst_diag (U : X.Opens) : IsIso (picGeoGlueFirst U U) := by
  haveI : IsIso (X.homOfLE (show U ⊓ U ≤ U from inf_le_left)) := by
    constructor
    refine ⟨X.homOfLE (show U ≤ U ⊓ U from le_inf le_rfl le_rfl), ?_, ?_⟩
    · rw [← cancel_mono (U ⊓ U : X.Opens).ι, Category.assoc,
        Scheme.homOfLE_ι, Scheme.homOfLE_ι, Category.id_comp]
    · rw [← cancel_mono U.ι, Category.assoc, Scheme.homOfLE_ι,
        Scheme.homOfLE_ι, Category.id_comp]
  unfold picGeoGlueFirst
  apply picGeoGlueMapIso

#print axioms picGeoGlueFirst_open
#print axioms picGeoGlueFirst_diag
end
end Q484.HeightFull
