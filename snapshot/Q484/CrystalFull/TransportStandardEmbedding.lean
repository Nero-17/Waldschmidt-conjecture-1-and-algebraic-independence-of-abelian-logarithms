import Q484.CrystalFull.TransportOverlapRange
import Q484.CrystalFull.TransportCechEquiv
import Q484.CrystalFull.TransportChangePull

namespace Q484.Crystal
universe u
variable {k K B : Type u} [Field k] [Field K] [Algebra k K] [CommRing B] [Algebra k B]
set_option maxHeartbeats 2400000

noncomputable def transportRangeEquiv (i : B →ₐ[k] K) (hi : Function.Injective i)
    (R : Subalgebra k K) (e : i.range = R) : B ≃ₐ[k] R :=
  AlgEquiv.ofBijective (i.codRestrict R (fun x => by rw [← e]; exact ⟨x,rfl⟩))
    ⟨fun _ _ h => hi (congrArg Subtype.val h),by
      intro y
      have hy : y.val ∈ i.range := e.symm ▸ y.property
      obtain ⟨x,hx⟩ := hy
      exact ⟨x,Subtype.ext hx⟩⟩

noncomputable def transportStandardEmbedding (E : WeierstrassCurve k)
    (hy : traceGenericY E.toAffine ≠ 0) :
    let X := traceGenericX E.toAffine
    let Y := traceGenericY E.toAffine
    let R := Algebra.adjoin k ({X,Y} : Set E.toAffine.FunctionField)
    let C := Algebra.adjoin k ({X/Y,Y⁻¹} : Set E.toAffine.FunctionField)
    transportH1 E ≃ₗ[k] transportSubH1 R C := by
  intro X Y R C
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
  exact transportCechEquiv (transportRangeEquiv i hi R ri) (transportRangeEquiv g hg C rg)
    (transportRangeEquiv f hf.1 (R ⊔ C) rf) (fun x => Subtype.ext (hf.2 x)) (fun _ => rfl)

end Q484.Crystal
