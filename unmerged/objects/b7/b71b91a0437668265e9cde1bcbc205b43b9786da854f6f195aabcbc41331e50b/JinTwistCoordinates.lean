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
def jinBaseRead : (fieldSource L ⟶ ambientBase B L) ≃ schemePoints B Pts where
  toFun y := Additive.ofMul (ambientForgetPoint y)
  invFun y := ambientBasePoint y.toMul
  left_inv := (ambientPointEquiv B L).right_inv
  right_inv y := congrArg Additive.ofMul ((ambientPointEquiv B L).left_inv y.toMul)

def jinPullCoordinates {M : Type} [AddCommGroup M] {N : ℕ}
    (π : M →+ schemePoints B Pts)
    (p : H ⟶ ambientBase B L) (n : ambientBase B L ⟶ ambientBase B L)
    (u : X ⟶ H) (v : X ⟶ ambientBase B L) (sq : IsPullback u v p n)
    (a : (fieldSource L ⟶ H) ≃ M)
    (hp : ∀ y, jinBaseRead (y ≫ p) = π (a y))
    (hn : ∀ y, jinBaseRead (y ≫ n) = N • jinBaseRead y) :
    (fieldSource L ⟶ X) ≃ nPullback N π where
  toFun x := ⟨(jinBaseRead (x ≫ v),a (x ≫ u)),by
    change N • jinBaseRead (x ≫ v) = π (a (x ≫ u))
    rw [← hn,← hp,Category.assoc,Category.assoc,sq.w]⟩
  invFun y := sq.lift (a.symm y.val.2) (jinBaseRead.symm y.val.1) (by
    apply jinBaseRead.injective
    rw [hp,hn,a.apply_symm_apply,Equiv.apply_symm_apply]
    exact (show N • y.val.1 = π y.val.2 from y.property).symm)
  left_inv x := by
    apply sq.hom_ext
    · exact (sq.lift_fst _ _ _).trans (a.symm_apply_apply _)
    · exact (sq.lift_snd _ _ _).trans (jinBaseRead.symm_apply_apply _)
  right_inv y := by
    apply Subtype.ext
    apply Prod.ext
    · exact (congrArg jinBaseRead (sq.lift_snd _ _ _)).trans (jinBaseRead.apply_symm_apply _)
    · exact (congrArg a (sq.lift_fst _ _ _)).trans (a.apply_symm_apply _)
theorem jinTwistCommutes {M M' : Type} [AddCommGroup M] [AddCommGroup M']
    (π : M →+ schemePoints B Pts) (π' : M' →+ schemePoints B Pts)
    (lift : M →+ M') (δ : jinTwistBase σ H ⟶ V)
    (p : H ⟶ ambientBase B L) (p' : V ⟶ ambientBase B L)
    (a : (fieldSource L ⟶ H) ≃ M) (a' : (fieldSource L ⟶ V) ≃ M')
    (hp : ∀ y, jinBaseRead (y ≫ p) = π (a y))
    (hp' : ∀ y, jinBaseRead (y ≫ p') = π' (a' y))
    (hover : δ ≫ p' = jinTwistArrow σ p)
    (hδ : ∀ y, a' (jinTwistPoint σ y ≫ δ) = lift (a y)) :
    ∀ h, σ • π h = π' (lift h) := by
  intro h
  obtain ⟨y,rfl⟩ := a.surjective h
  rw [← hδ,← hp',← hp,Category.assoc,hover]
  exact (jinTwistRead_smul σ p y).symm
#print axioms jinTwistCommutes
#print axioms jinPullCoordinates
#print axioms jinTwistCoordinates
end
end Q484.JointCrystal
