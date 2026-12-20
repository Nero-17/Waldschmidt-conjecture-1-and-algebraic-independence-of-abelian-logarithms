import Q484.HeightFull.PicTotalCharts

open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull
noncomputable section
variable {P : Scheme.{0}}

theorem descendOpenFirst (U : P.Opens) :
    IsIso (P.homOfLE (show U ⊓ U ≤ U from inf_le_left)) := by
  constructor
  refine ⟨P.homOfLE (show U ≤ U ⊓ U from le_inf le_rfl le_rfl), ?_, ?_⟩
  · rw [← cancel_mono (U ⊓ U : P.Opens).ι, Category.assoc,
      Scheme.homOfLE_ι, Scheme.homOfLE_ι, Category.id_comp]
  · rw [← cancel_mono U.ι, Category.assoc, Scheme.homOfLE_ι,
      Scheme.homOfLE_ι, Category.id_comp]

def descendOpenFirstMap (U V : P.Opens) :
    (U ⊓ V : P.Opens).toScheme ⟶ U.toScheme :=
  P.homOfLE (show U ⊓ V ≤ U from inf_le_left)

instance descendOpenFirstMap_open (U V : P.Opens) :
    IsOpenImmersion (descendOpenFirstMap U V) := by
  unfold descendOpenFirstMap
  infer_instance

@[reassoc] theorem descendOpenFirstMap_ι (U V : P.Opens) :
    descendOpenFirstMap U V ≫ U.ι = (U ⊓ V : P.Opens).ι := by
  unfold descendOpenFirstMap
  rw [Scheme.homOfLE_ι]

#print axioms descendOpenFirst
#print axioms descendOpenFirstMap_open
#print axioms descendOpenFirstMap_ι
end
end Q484.HeightFull
