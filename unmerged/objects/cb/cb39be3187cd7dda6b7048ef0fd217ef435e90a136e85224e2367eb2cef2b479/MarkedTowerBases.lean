import Q484.HeightFull.SigmaScale
import Q484.HeightFull.PrescribedTransfer
import Q484.Height.ColumnFiniteBasis

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open IntegralTorus Q484.Main Q484.Signed Q484.Scales WeierstrassCurve.Affine Q484.Readout Q484.Geometry
variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K] [NumberField K] [DecidableEq K] [Field L] [CharZero L] [Algebra K L] 
   [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
  (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]


set_option maxHeartbeats 5000000 in
theorem marked_tower_bases
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ (Point (W.baseChange L)))
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (sections : ∀ j, ∀ y : B.left, ∃ U : B.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ (S j).left, s ≫ (f j).left = U.ι)
    (kernel₁ : ∀ j, IsPullback (incl j) (lineBase _) (f j) 1)
    (mul : ∀ j (a b : Additive Lˣ), unitPoint K L Unit (fun _ => a+b) ≫ incl j =
      (unitPoint K L Unit (fun _ => a) ≫ incl j) * (unitPoint K L Unit (fun _ => b) ≫ incl j))
    (incMap : ∀ j, Additive Lˣ →+ fieldRows (S j) L)
    (hex : ∀ j y, identify (mapFieldPoints (L := L) (f j) y) = 0 ↔ ∃ z, incMap j z = y)
    (hi : ∀ j z, (incMap j z).toMul = unitPoint K L Unit (fun _ => z) ≫ incl j)
    {M : Type} [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
    (N : ℕ) [NeZero N]
    (ontoG : Function.Surjective (torsionProjection N (towerPoints K M L G)))
    (ontoB : Function.Surjective (torsionProjection N (towerPoints K M L B))) :
    let ha := torsionCountOfPeriods W exp Λ hexp hinj exactness
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
    let i := realizedInjection π incMap hex φ
    let p := realizedProjection π φ
    let betti := algebraicBettiBasis W L exp Λ hexp hinj exactness N (NeZero.ne _) (ha _ (NeZero.ne _))
    ∃ (β : killedBy N (schemePoints B (Over.mk (fieldSpecMap K M))) ≃+ ZMod N × ZMod N)
      (basis : killedBy N (schemePoints G (Over.mk (fieldSpecMap K M))) ≃+ TorsionCoords I N),
      (∀ z, β z = betti (centerRestrict N identify (torsionProjection N (towerPoints K M L B) z))) ∧
      (∀ z, (basis z).1 = coordinateKilledBy N I betti
        (torsionProjection N p (torsionProjection N (towerPoints K M L G) z))) ∧
      (∀ z w, torsionProjection N (towerPoints K M L G) z = torsionProjection N i w →
        (basis z).2 = coordinateKilledBy N (PairIndex I) (canonicalBettiRoot L N (NeZero.ne _)) w) := by
  intro ha π φ i p betti
  have hb : Function.Bijective (torsionProjection N (towerPoints K M L B)) :=
    ⟨fun _ _ h => Subtype.ext (towerPoints_injective K M L B (congrArg Subtype.val h)),ontoB⟩
  have lines (j) : Function.Surjective (π j) ∧ Function.Injective (incMap j) := by
    obtain ⟨u,hu,surj,inj,_⟩ := single_kernel_fields W identify (f j) (sections j)
      (incl j) _ (kernel₁ j) (mul j)
    have eq : incMap j = u := by
      apply DFunLike.ext
      intro z
      exact Additive.toMul.injective ((hi j z).trans (hu z).symm)
    exact ⟨surj,eq.symm ▸ inj⟩
  have hin : Function.Injective i :=
    φ.symm.injective.comp (fibreInjection_injective π incMap hex (fun j => (lines j).2))
  have hout : Function.Surjective p :=
    (fibreProjection_surjective π (fun j => (lines j).1)).comp φ.surjective
  have he (y) : p y = 0 ↔ ∃ z, i z = y := by
    change fibreProjection π (φ y) = 0 ↔ ∃ z, φ.symm (fibreInjection π incMap hex z) = y
    rw [fibre_exact π incMap hex]
    exact exists_congr fun z => (φ.symm_apply_eq).symm
  obtain ⟨basis,hbetti,ktor⟩ := column_finite_basis N (towerPoints K M L G)
    (towerPoints_injective K M L G) ontoG i p hin hout he (splitTorus_divisible N (NeZero.pos _))
    (coordinateKilledBy N (PairIndex I) (canonicalBettiRoot L N (NeZero.ne _)))
    (coordinateKilledBy N I betti)
  exact ⟨(AddEquiv.ofBijective _ hb).trans ((centerRestrict N identify).trans betti),
    basis,fun _ => rfl,hbetti,ktor⟩

#print axioms marked_tower_bases
end Q484.Height
