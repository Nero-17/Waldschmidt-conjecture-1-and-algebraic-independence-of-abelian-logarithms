import Q484.CrystalFull.TransportSubEdge
namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {k : Type u} [Field k]
set_option maxHeartbeats 3000000

theorem transport_standard_edge (E : WeierstrassCurve k) (hy : traceGenericY E.toAffine ≠ 0) :
    let X := traceGenericX E.toAffine
    let Y := traceGenericY E.toAffine
    let R := Algebra.adjoin k ({X,Y} : Set E.toAffine.FunctionField)
    let C := Algebra.adjoin k ({X/Y,Y⁻¹} : Set E.toAffine.FunctionField)
    ∀ w, transportSubEdge R C (transportStandardEmbedding E hy w) =
      transportModPull (IsScalarTower.toAlgHom k E.toAffine.CoordinateRing E.toAffine.FunctionField)
        (transportEdge k E.toAffine.CoordinateRing (pdInfinityRing E.toAffine)
          (pdAffineIntersection E.toAffine) w) := by
  intro X Y R C w
  let W := E.toAffine
  let i := IsScalarTower.toAlgHom k W.CoordinateRing W.FunctionField
  have hi : Function.Injective i := IsFractionRing.injective W.CoordinateRing W.FunctionField
  let f := Classical.choose (transport_overlap_embedding W hy)
  have hf := Classical.choose_spec (transport_overlap_embedding W hy)
  let j := IsScalarTower.toAlgHom k (pdInfinityRing W) (pdInfinityIntersection W)
  let g := f.comp ((pdOverlapIso W).symm.toAlgHom.comp j)
  have hj : Function.Injective j := transport_infinity_injective W _
  have hg : Function.Injective g := hf.1.comp ((pdOverlapIso W).symm.injective.comp hj)
  have ri : i.range = R := transport_affine_range W
  have rg : g.range = C := (transport_overlap_range W hy f hf.2).1
  have rf : f.range = R ⊔ C := by
    change f.range = R ⊔ C
    rw [← ri,← rg]
    exact (transport_overlap_range W hy f hf.2).2
  letI := transportAlg (show R ≤ R ⊔ C from le_sup_left)
  letI := transportAlg (show C ≤ R ⊔ C from le_sup_right)
  letI := transportBaseTower (show R ≤ R ⊔ C from le_sup_left)
  letI := transportBaseTower (show C ≤ R ⊔ C from le_sup_right)
  let l := (transportRangeEquiv i hi R ri).toAlgHom
  let r := (transportRangeEquiv g hg C rg).toAlgHom
  let h := (transportRangeEquiv f hf.1 (R ⊔ C) rf).toAlgHom
  have hl : ∀ x, h (algebraMap W.CoordinateRing (pdAffineIntersection W) x) =
      algebraMap R ↥(R ⊔ C : Subalgebra k W.FunctionField) (l x) := fun x => Subtype.ext (hf.2 x)
  have hr : ∀ x, h (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x) =
      algebraMap C ↥(R ⊔ C : Subalgebra k W.FunctionField) (r x) := fun _ => rfl
  exact (congrArg (transportModPull R.val) (transport_edge_maps l r h hl hr w)).trans
    (transport_mod_comp l R.val _)

theorem transport_standard_form [CharZero k] (E : WeierstrassCurve k) [E.IsElliptic]
    (hy : traceGenericY E.toAffine ≠ 0) (p : k × k) :
    let X := traceGenericX E.toAffine
    let Y := traceGenericY E.toAffine
    let R := Algebra.adjoin k ({X,Y} : Set E.toAffine.FunctionField)
    let C := Algebra.adjoin k ({X/Y,Y⁻¹} : Set E.toAffine.FunctionField)
    transportSubEdge R C (transportStandardEmbedding E hy ((traceTransportBasis E.toAffine).equiv p)) =
      Submodule.Quotient.mk (p := LinearMap.range (D k E.toAffine.FunctionField).toLinearMap)
        (transportGenericForm E.toAffine p) := by
  intro X Y R C
  rw [transport_standard_edge E hy]
  simp only [transportEdge,LinearMap.comp_apply,LinearEquiv.coe_coe,trace_basis_forms_equiv]
  exact congrArg (Submodule.Quotient.mk (p := LinearMap.range (D k E.toAffine.FunctionField).toLinearMap))
    (transport_pd_tower ((traceTransportBasis E.toAffine).vector p).val.1.1)

end Q484.Crystal
