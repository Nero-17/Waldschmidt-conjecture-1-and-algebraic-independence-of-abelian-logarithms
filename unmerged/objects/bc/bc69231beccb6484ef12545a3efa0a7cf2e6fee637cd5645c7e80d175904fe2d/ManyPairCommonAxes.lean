import Q484.JointCrystal.ManyPairPoints
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping Q484.Crystal
open WeierstrassCurve.Affine
attribute [local instance] primeFact weierstrassAction
set_option maxHeartbeats 2000000
theorem manyPairCommonAxes {ι : Type} [Fintype ι] [DecidableEq ι]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois K Ω]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (N : ℕ) [NeZero N] (M : IntermediateField K Ω) [Normal K M] [DecidableEq M]
    (ρ : (M ≃ₐ[K] M) →* CoordinateAut (Q484.CrystalFull.Letter ι) N)
    (decode : ∀ (g : Ω ≃ₐ[K] Ω) x i t, manyNodeDecode betti N (ρ (g.restrictNormal M) x) i t =
          torsionTranslate N g (manyNodeDecode betti N x i t))
    {J : Type} (axis : J → Option ι) :
    (∀ j, ∀ x : killedBy N ((E (axis j)).baseChange Ω).Point, ∀ b,
      affineCoords _ x.val b ∈ M) ∧
    ∃ β : ∀ j, killedBy N ((E (axis j)).baseChange M).Point ≃+ ZMod N × ZMod N,
      ∀ j x, Point.map (W' := E (axis j)) (IsScalarTower.toAlgHom K M Ω) (((β j).symm x).val) =
        (((betti (axis j)).basis N (NeZero.ne N)).symm x).val := by
  refine ⟨fun j => manyPairCoords betti N M ρ decode (axis j),?_⟩
  have lift (i : Option ι) : Function.Bijective (torsionProjection N
      (Point.map (W' := E i) (IsScalarTower.toAlgHom K M Ω))) := by
    refine ⟨fun _ _ h => Subtype.ext (Point.map_injective (W' := E i)
      (IsScalarTower.toAlgHom K M Ω) (congrArg Subtype.val h)), ?_⟩
    intro x
    obtain ⟨p,hp⟩ := manyPairDescend betti N M ρ decode i x
    exact ⟨p,Subtype.ext hp⟩
  let e := fun i => AddEquiv.ofBijective _ (lift i)
  refine ⟨fun j => (e (axis j)).trans ((betti (axis j)).basis N (NeZero.ne N)),?_⟩
  intro j x
  exact congrArg Subtype.val ((e (axis j)).apply_symm_apply
    (((betti (axis j)).basis N (NeZero.ne N)).symm x))
#print axioms manyPairCommonAxes
end Q484.JointCrystal
