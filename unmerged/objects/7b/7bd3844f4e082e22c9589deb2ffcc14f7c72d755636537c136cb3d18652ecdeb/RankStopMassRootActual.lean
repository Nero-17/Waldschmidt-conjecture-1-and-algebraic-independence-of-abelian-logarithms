import Q484.HeightFull.RankStopMassRoot
import Q484.HeightFull.TorusGalois
import Q484.Height.SchemeFibre
import Q484.Height.FibreChange
import Q484.Height.FibreRealization
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division Q484.Height.IntegralTorus
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
theorem rankStopMassRootActual {K L I A : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field L] [Algebra K L] [IsGalois K L] [IsAlgClosed L] [Algebra L ℂ]
    [LinearOrder I] [Fintype I] [Nonempty I] [AddCommGroup A]
    {G B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : fieldRows B L ≃+ A)
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (value : ∀ j, fieldRows (S j) L → ℂ)
    (axis : ∀ j (a : Additive Lˣ), value j (Additive.ofMul (unitPoint K L Unit (fun _ => a) ≫ incl j)) =
      algebraMap L ℂ (a.toMul : L))
    (incMap : ∀ j, Additive Lˣ →+ fieldRows (S j) L)
    (hex : ∀ j y, identify (mapFieldPoints (L := L) (f j) y) = 0 ↔ ∃ z, incMap j z = y)
    (hinc : ∀ j z, (incMap j z).toMul = unitPoint K L Unit (fun _ => z) ≫ incl j)
    (τ : L →ₐ[K] ℂ) (fields : ℕ → IntermediateField K L) (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (split : ∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (fields t) L G))) :
    ∃ root : ∀ t, ZMod (N t) ≃+ killedBy (N t) (Additive (fields t)ˣ),
      ∀ t, ((τ.comp (fields t).val).restrictScalars ℚ) ((root t 1).val.toMul : fields t) =
        Complex.exp (2 * Real.pi * Complex.I / (N t:ℂ)) := by
  let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L:=L) (f j))
  let φ := (schemeFibreEquiv (L:=L) f arrow v sq).trans
    (fibreChange identify (fun j => mapFieldPoints (L:=L) (f j)))
  let i := realizedInjection π incMap hex φ
  letI : Nonempty (PairIndex I) := ⟨⟨(Classical.arbitrary I, Classical.arbitrary I),le_rfl⟩⟩
  have hinj (j) : Function.Injective (incMap j) := by
    intro a b h
    apply Additive.toMul.injective
    apply Units.ext
    apply (algebraMap L ℂ).injective
    rw [← axis j, ← axis j, ← hinc, ← hinc, h]
  refine rankStopMassRoot τ fields N i (φ.symm.injective.comp (fibreInjection_injective π incMap hex hinj)) ?_ split
  intro σ z
  have hcomp (a : PairIndex I → Additive Lˣ) : φ (i a) = fibreInjection π incMap hex a :=
    φ.apply_symm_apply _
  apply φ.injective
  rw [hcomp]
  apply Subtype.ext
  apply Prod.ext
  · funext k
    have hz : identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) k)
        (i (fun _ => Additive.ofMul z))) = 0 :=
      congrArg (fun x => x.val.1 k) (hcomp (fun _ => Additive.ofMul z))
    have hz' := identify.injective (hz.trans (map_zero identify).symm)
    change identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) k) (σ • i _)) = 0
    rw [mapFieldPoints_smul,hz',smul_zero,map_zero]
  · funext j
    have hj : mapFieldPoints (v ≫ Pi.π S j) (i (fun _ => Additive.ofMul z)) = incMap j (Additive.ofMul z) :=
      congrArg (fun x => x.val.2 j) (hcomp (fun _ => Additive.ofMul z))
    change mapFieldPoints (v ≫ Pi.π S j) (σ • i _) = incMap j _
    rw [mapFieldPoints_smul,hj]
    apply Additive.toMul.injective
    change galoisArrow σ ≫ (incMap j (Additive.ofMul z)).toMul = _
    rw [hinc,hinc,← Category.assoc,unitPoint_galois]
    rfl
#print axioms rankStopMassRootActual
end Q484.Height
