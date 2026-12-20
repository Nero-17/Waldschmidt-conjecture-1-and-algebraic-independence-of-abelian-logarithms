import Q484.HeightFull.SigmaExtensionPower
import Q484.HeightFull.MarkedUnitSectionLift
import Q484.HeightFull.RankStopMilneModel
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Readout
open Q484.Height Q484.Crystal WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2600000
variable {K M L I : Type} [Field K] [Field M] [Field L]
    [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L]
    [CharZero M] [LinearOrder I] [Fintype I]
    {A : AbelianVariety K} (E : VectorExtension A)
    {G G₀ : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj G₀] [IsCommMonObj G₀]
    (u₀ : G₀ ⟶ (∏ᶜ fun _ : I => A.variety))
    [∀ i, IsMonHom (u₀ ≫ Pi.π (fun _ : I => A.variety) i)]
    (r₀ : G ⟶ G₀) (vE : G ⟶ ∏ᶜ fun _ : I => E.total)
    (joint : IsPullback r₀ vE u₀ (Pi.lift fun i => Pi.π (fun _ : I => E.total) i ≫ E.projection))
    [IsMonHom r₀] [∀ i, IsMonHom (vE ≫ Pi.π (fun _ : I => E.total) i)]
include joint
open Q484.Height.IntegralTorus Q484.Stopping Q484.Upper Q484.Main

theorem rankStopSectionProjection
    {J : I → Type} {T : ∀ i : I, J i → Over (Spec (.of K))}
    [∀ i j, GrpObj (T i j)] [∀ i j, IsCommMonObj (T i j)]
    (v : ∀ i j, G₀ ⟶ T i j) [∀ i j, IsMonHom (v i j)]
    (πT : ∀ i j, schemePoints (T i j) (Over.mk (fieldSpecMap K M)) →+ A.pointsOver M)
    (proj : ∀ i j z, πT i j (mapFieldPoints (v i j) z) =
      mapFieldPoints (u₀ ≫ Pi.π (fun _ : I => A.variety) i) z)
    {N : ℕ} [NeZero N]
    (basis : killedBy N (schemePoints G (Over.mk (fieldSpecMap K M))) ≃+ TorsionCoords I N)
    (β : killedBy N (A.pointsOver M) ≃+ ZMod N × ZMod N)
    (hbase : ∀ x i, E.project _ (mapFieldPoints (vE ≫ Pi.π (fun _ : I => E.total) i)
      (basis.symm x).val) = (β.symm (x.1 i)).val) :
    let p := AddMonoidHom.pi (fun i => mapFieldPoints (L:=M) (vE ≫ Pi.π (fun _ : I => E.total) i))
    let π := fun i => (mapFieldPoints (L:=M) (u₀ ≫ Pi.π (fun _ : I => A.variety) i)).comp
      (mapFieldPoints (L:=M) r₀)
    let liftT := fun i j => (mapFieldPoints (L:=M) (v i j)).comp (mapFieldPoints (L:=M) r₀)
    (∀ (z : killedBy N (schemePoints G (Over.mk (fieldSpecMap K M)))) i, π i z.val = (β.symm ((basis z).1 i)).val) ∧
    (∀ (g : M ≃ₐ[K] M) z i, p (g • z) i = g • p z i) ∧
    (∀ i a, π i a = E.project _ (p a i)) ∧
    (∀ i j z, πT i j (liftT i j z) = E.project _ (p z i)) ∧
    (∀ (g : M ≃ₐ[K] M) i j z, liftT i j (g • z) = g • liftT i j z) := by
  intro p π liftT
  have sq : ∀ i a, π i a = E.project _ (p a i) := by
    intro i a
    apply Additive.toMul.injective
    change (a.toMul ≫ r₀) ≫ u₀ ≫ Pi.π _ i =
      (a.toMul ≫ vE ≫ Pi.π _ i) ≫ E.projection
    simp only [Category.assoc]
    rw [← Category.assoc r₀ u₀,joint.w]
    simp only [Category.assoc,Pi.lift_comp_π]
  refine ⟨?_, fun g z i => mapFieldPoints_smul (vE ≫ Pi.π (fun _ : I => E.total) i) g z,
    sq, fun i j z => (proj i j _).trans (sq i z), ?_⟩
  · intro z i
    rw [sq,← hbase (basis z) i,basis.symm_apply_apply]
    rfl
  · intro g i j z
    simp only [liftT,AddMonoidHom.comp_apply,mapFieldPoints_smul]

#print axioms rankStopSectionProjection
end Q484.HeightFull


namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.Height
open scoped CategoryTheory.MonObj
theorem rankStopSectionArrow {k F : Type} [Field k] [Field F] [Algebra k F]
    {U T B : Over (Spec (.of k))} [GrpObj U] [IsCommMonObj U]
    [GrpObj T] [IsCommMonObj T] [GrpObj B] [IsCommMonObj B]
    (l : U ⟶ T) (p : T ⟶ B) (b : U ⟶ B)
    [IsMonHom l] [IsMonHom p] [IsMonHom b] (sq : l ≫ p = b)
    (z : schemePoints U (Over.mk (fieldSpecMap k F))) :
    mapFieldPoints p (mapFieldPoints l z) = mapFieldPoints b z := by
  apply Additive.toMul.injective
  change (z.toMul ≫ l) ≫ p = z.toMul ≫ b
  rw [Category.assoc,sq]

theorem rankStopSectionLift {B F T H U : Type}
    [AddCommGroup B] [Field F] [AddCommGroup T] [AddCommGroup H] [AddCommGroup U]
    (D : SigmaExtension B F) (q : B) (p : T →+ H) (κ : p.ker ≃+ Additive Fˣ)
    (s : H → T) (hs : ∀ a, p (s a) = a) (φ : H →+ B)
    (hμ : ∀ a b, κ ⟨s a + s b - s (a+b), by
      change p _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) q)
    (l : U →+ T) (π : U →+ H) (sq : ∀ x, p (l x) = π x) (x : U) :
    D.model.π q (((D.sectionLift q p κ s hs φ hμ).comp l) x) = φ (π x) :=
  (D.sectionLift_base q p κ s hs φ hμ (l x)).trans (congrArg φ (sq x))

#print axioms rankStopSectionArrow
#print axioms rankStopSectionLift
end Q484.HeightFull
