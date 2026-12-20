import Q484.HeightComplex.RankArchJointRoot
import Q484.Height.FibreRealization
import Q484.Height.SchemeFibre
import Q484.HeightFull.TorusGalois
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division IntegralTorus
set_option maxHeartbeats 1200000
variable {K Ω I : Type} [Field K] [Field Ω] [Algebra K Ω] [LinearOrder I] [Fintype I]
  {B G : Over (Spec (.of K))} {H : PairIndex I → Over (Spec (.of K))}
  (π : ∀ j, H j ⟶ B)
  (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ H))
  (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow π))
  [GrpObj B] [IsCommMonObj B] [GrpObj G] [IsCommMonObj G]
  [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)] [∀ j, IsMonHom (π j)]
  [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)] [∀ j, IsMonHom (v ≫ Pi.π H j)]

theorem rankArchRealizedGal
    (incl : ∀ j, schemeTorus K Unit ⟶ H j)
    (inc : ∀ j, Additive Ωˣ →+ fieldRows (H j) Ω)
    (hex : ∀ j y, mapFieldPoints (L:=Ω) (π j) y = 0 ↔ ∃ z, inc j z = y)
    (hv : ∀ j z, (inc j z).toMul = unitPoint K Ω Unit (fun _ => z) ≫ incl j) :
    let i := realizedInjection (fun j => mapFieldPoints (L:=Ω) (π j)) inc hex
      (schemeFibreEquiv π u v sq)
    ∀ (σ : Ω ≃ₐ[K] Ω) (z : Ωˣ), σ • i (fun _ => Additive.ofMul z) =
      i (fun _ => Additive.ofMul (Units.map σ.toMonoidHom z)) := by
  intro i σ z
  let φ := schemeFibreEquiv (L:=Ω) π u v sq
  let f := fibreInjection (fun j => mapFieldPoints (L:=Ω) (π j)) inc hex
  have inv (a : Ωˣ) : φ (i (fun _ => Additive.ofMul a)) = f (fun _ => Additive.ofMul a) :=
    φ.apply_symm_apply _
  let g : (⊤ : Subgroup (Ω ≃ₐ[K] Ω)) := ⟨σ,trivial⟩
  letI := fibreGalois (fun j => mapFieldPoints (L:=Ω) (π j))
      (fun (τ : (⊤ : Subgroup (Ω ≃ₐ[K] Ω))) j x => mapFieldPoints_smul (π j) τ.val x)
  apply φ.injective
  refine (schemeFibreEquiv_smul π u v sq ⊤ g _).trans ?_
  change g • φ (i _) = φ (i _)
  rw [inv,inv]
  apply Subtype.ext
  apply Prod.ext
  · exact smul_zero g
  · funext j
    apply Additive.toMul.injective
    change galoisArrow σ ≫ (inc j _).toMul = (inc j _).toMul
    rw [hv,hv,← Category.assoc,unitPoint_galois]
    rfl
#print axioms rankArchRealizedGal
end Q484.Height
