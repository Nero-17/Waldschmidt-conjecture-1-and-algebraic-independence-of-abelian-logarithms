import Q484.JointCrystal.ManyPairPoints
import Q484.JointCrystal.ManyPairVectorModel
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry WeierstrassCurve.Affine
open Q484.CrystalFull Q484.General Q484.Upper Q484.Stopping Q484.Crystal
open scoped CategoryTheory.MonObj
open Q484.HeightFull Q484.AddSection Q484.AddGraph
attribute [local instance] sectionAlgebra weierstrassAction primeFact
set_option maxHeartbeats 2400000
noncomputable section

theorem manyPairActualBasis {S K Ω : Type} [Fintype S] [DecidableEq S]
    [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [DecidableEq Ω]
    [Algebra Ω ℂ] [IsGalois K Ω]
    {W : Option S → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (W i) Ω)
    (N : ℕ) [NeZero N] (F : IntermediateField K Ω) [Normal K F] [DecidableEq F]
    (ρ : (F ≃ₐ[K] F) →* CoordinateAut (Q484.CrystalFull.Letter S) N)
    (decode : ∀ (g : Ω ≃ₐ[K] Ω) x i t, manyNodeDecode betti N (ρ (g.restrictNormal F) x) i t =
      torsionTranslate N g (manyNodeDecode betti N x i t))
    (M : Option S → ManyNodeVectorModel K)
    (φ : ∀ i, (M i).A.pointsOver F →+ Point ((W i).baseChange F))
    (inj : ∀ i, Function.Injective (φ i)) (surj : ∀ i, Function.Surjective (φ i)) :
    ∃ (_β : ∀ i, killedBy N ((M i).A.pointsOver F) ≃+ ZMod N × ZMod N)
      (q : ∀ i, killedBy N ((W i).baseChange F).Point → killedBy N ((M i).A.pointsOver F)),
      ∀ i p, φ i (q i p).val = p.val := by
  have bij (i : Option S) : Function.Bijective (torsionProjection N (φ i)) := by
    refine ⟨fun _ _ e => Subtype.ext (inj i (congrArg Subtype.val e)), ?_⟩
    intro p
    obtain ⟨x,hx⟩ := surj i p.val
    have hNx : N • x = 0 := by
      apply inj i
      rw [map_nsmul,hx,map_zero]
      exact p.property
    exact ⟨⟨x,hNx⟩,Subtype.ext hx⟩
  let e := fun i => AddEquiv.ofBijective (torsionProjection N (φ i)) (bij i)
  have lift (i : Option S) : Function.Bijective (torsionProjection N
      (Point.map (W' := W i) (IsScalarTower.toAlgHom K F Ω))) := by
    refine ⟨fun _ _ h => Subtype.ext (Point.map_injective (W' := W i)
      (IsScalarTower.toAlgHom K F Ω) (congrArg Subtype.val h)), ?_⟩
    intro x
    obtain ⟨p,hp⟩ := manyPairDescend betti N F ρ decode i x
    exact ⟨p,Subtype.ext hp⟩
  refine ⟨fun i => ((e i).trans (AddEquiv.ofBijective _ (lift i))).trans
    ((betti i).basis N (NeZero.ne N)), fun i p => (e i).symm p, ?_⟩
  intro i p
  exact congrArg Subtype.val ((e i).apply_symm_apply p)

#print axioms manyPairActualBasis
end
end Q484.JointCrystal
