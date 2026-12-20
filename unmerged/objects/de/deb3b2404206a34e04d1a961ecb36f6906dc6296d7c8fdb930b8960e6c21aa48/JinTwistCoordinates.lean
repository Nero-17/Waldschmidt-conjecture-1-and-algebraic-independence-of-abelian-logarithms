import Q484.JointCrystal.JinTwistSecond
import Q484.Height.SectionPull
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8192
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  (σ : L ≃ₐ[K] L) {X H V U : Over (Spec (.of L))} {Y B : Over (Spec (.of K))}
  [GrpObj Y] [IsCommMonObj Y] [GrpObj B] [IsCommMonObj B]
local notation "G" => Over.pullback (jinSigma σ)
local notation "Pts" => Over.mk (fieldSpecMap K L)

def jinReadPhi {M : Type} [AddCommGroup M] {N : ℕ} {π : M →+ schemePoints B Pts}
    (c : (fieldSource L ⟶ X) ≃ nPullback N π) (φ : X ⟶ ambientBase Y L)
    (x : nPullback N π) : schemePoints Y Pts :=
  Additive.ofMul (ambientForgetPoint (c.symm x ≫ φ))

theorem jinTwistCoordinates {M M' : Type} [AddCommGroup M] [AddCommGroup M']
    {N : ℕ} (π : M →+ schemePoints B Pts) (π' : M' →+ schemePoints B Pts)
    (lift : M →+ M') (comm : ∀ h, σ • π h = π' (lift h))
    (u : X ⟶ H) (v : X ⟶ ambientBase B L)
    (δ : jinTwistBase σ H ⟶ V) (p : V ⟶ ambientBase B L)
    (n : ambientBase B L ⟶ ambientBase B L)
    (u' : U ⟶ V) (v' : U ⟶ ambientBase B L) (sq : IsPullback u' v' p n)
    (e : ((G).map u ≫ δ) ≫ p = jinTwistArrow σ v ≫ n)
    (c : (fieldSource L ⟶ X) ≃ nPullback N π)
    (c' : (fieldSource L ⟶ U) ≃ nPullback N π')
    (a : (fieldSource L ⟶ H) → M) (a' : (fieldSource L ⟶ V) → M')
    (hc : ∀ t, (c t).val = (Additive.ofMul (ambientForgetPoint (t ≫ v)), a (t ≫ u)))
    (hc' : ∀ t, (c' t).val = (Additive.ofMul (ambientForgetPoint (t ≫ v')), a' (t ≫ u')))
    (hδ : ∀ y, a' (jinTwistPoint σ y ≫ δ) = lift (a y))
    (φ : X ⟶ ambientBase Y L) (ψ : U ⟶ ambientBase Y L) (x : nPullback N π) :
    let t := jinTwistPoint σ (c.symm x)
    let g := sq.lift ((G).map u ≫ δ) (jinTwistArrow σ v) e ≫ ψ
    Additive.ofMul (ambientForgetPoint (t ≫ jinTwistArrow σ φ)) = σ • jinReadPhi c φ x ∧
    Additive.ofMul (ambientForgetPoint (t ≫ g)) =
      jinReadPhi c' ψ (nPullbackMap N π π' (pullBaseMap σ) lift comm x) := by
  intro t g
  refine ⟨jinTwistRead_smul σ φ (c.symm x),?_⟩
  have h := jinTwistSecondPoint σ u v δ p n u' v' sq e (c.symm x)
  have hx := hc (c.symm x)
  rw [c.apply_symm_apply] at hx
  have he : c' (t ≫ sq.lift ((G).map u ≫ δ) (jinTwistArrow σ v) e) =
      nPullbackMap N π π' (pullBaseMap σ) lift comm x := by
    apply Subtype.ext
    rw [hc']
    change (_,_) = (σ • x.val.1,lift x.val.2)
    rw [hx, h.1, h.2,hδ]
    rfl
  unfold g jinReadPhi
  rw [← he,c'.symm_apply_apply,Category.assoc]
#print axioms jinTwistCoordinates
end
end Q484.JointCrystal
