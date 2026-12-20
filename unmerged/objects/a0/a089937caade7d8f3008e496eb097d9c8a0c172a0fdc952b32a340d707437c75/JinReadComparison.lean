import Q484.JointCrystal.JinTwistCoordinates
import Q484.JointCrystal.CurveMultiplyHom
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 8192
variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X H : Over (Spec (.of L))} {Y B : Over (Spec (.of K))}
    [GrpObj X] [IsCommMonObj X] [GrpObj H] [IsCommMonObj H]
    [GrpObj Y] [IsCommMonObj Y] [GrpObj B] [IsCommMonObj B]
local notation "Pts" => Over.mk (fieldSpecMap K L)
local notation "F" => Over.pullback (fieldSpecMap K L)

def jinReadProjection (p : H ⟶ ambientBase B L) [IsMonHom p] :
    schemePoints H (fieldSource L) →+ schemePoints B Pts :=
  AddMonoidHom.mk' (fun y => jinBaseRead (y.toMul ≫ p)) (by
    intro a b
    change Additive.ofMul (ambientForgetPoint ((a.toMul * b.toMul) ≫ p)) = _
    rw [MonObj.mul_comp,ambientForgetPoint_mul]
    rfl)

theorem jinReadBaseMap (p : Y ⟶ B) (x : fieldSource L ⟶ ambientBase Y L) :
    ambientForgetPoint (x ≫ (F).map p) = ambientForgetPoint x ≫ p := by
  apply Over.OverMorphism.ext
  change (x.left ≫ ((F).map p).left) ≫ pullback.fst B.hom (fieldSpecMap K L) =
    (x.left ≫ pullback.fst Y.hom (fieldSpecMap K L)) ≫ p.left
  rw [Category.assoc,Category.assoc]
  exact congrArg (x.left ≫ ·) (pullback.lift_fst _ _ _)

theorem jinReadMultiply (A : AbelianVariety K) (m : ℕ)
    (y : fieldSource L ⟶ ambientBase A.variety L) :
    jinBaseRead (y ≫ (F).map (A.multiplication (m : ℤ))) = m • jinBaseRead y := by
  apply Additive.toMul.injective
  change ambientForgetPoint (y ≫ (F).map (A.multiplication (m : ℤ))) = _
  rw [jinReadBaseMap]
  change (jinBaseRead y).toMul ≫ A.multiplication (m : ℤ) = _
  rw [A.multiplication_apply,natCast_zsmul]

variable (N : ℕ) (p : H ⟶ ambientBase B L) [IsMonHom p]
    (n : ambientBase B L ⟶ ambientBase B L)
    (u : X ⟶ H) (v : X ⟶ ambientBase B L) [IsMonHom u] [IsMonHom v]
    (sq : IsPullback u v p n)
    (hn : ∀ y, jinBaseRead (y ≫ n) = N • jinBaseRead y)

def jinPullRead :=
  jinPullCoordinates (jinReadProjection p) p n u v sq
    (show (fieldSource L ⟶ H) ≃ schemePoints H (fieldSource L) from
      ⟨Additive.ofMul,Additive.toMul,fun _ => rfl,fun _ => rfl⟩) (fun _ => rfl) hn

def jinReadComparison (φ : X ≅ ambientBase Y L) [IsMonHom φ.hom] :
    nPullback N (jinReadProjection p) ≃+ schemePoints Y Pts where
  toFun := jinReadPhi (jinPullRead N p n u v sq hn) φ.hom
  invFun y := jinPullRead N p n u v sq hn (ambientBasePoint y.toMul ≫ φ.inv)
  left_inv x := by
    let c := jinPullRead N p n u v sq hn
    change c (ambientBasePoint (ambientForgetPoint (c.symm x ≫ φ.hom)) ≫ φ.inv) = x
    rw [show ∀ y : fieldSource L ⟶ ambientBase Y L, ambientBasePoint (ambientForgetPoint y) = y
      from (ambientPointEquiv Y L).right_inv,Category.assoc,φ.hom_inv_id,Category.comp_id]
    exact Equiv.apply_symm_apply _ _
  right_inv y := by
    let c := jinPullRead N p n u v sq hn
    change Additive.ofMul (ambientForgetPoint (c.symm (c (ambientBasePoint y.toMul ≫ φ.inv)) ≫ φ.hom)) = y
    rw [Equiv.symm_apply_apply,Category.assoc,φ.inv_hom_id,Category.comp_id]
    exact congrArg Additive.ofMul ((ambientPointEquiv Y L).left_inv y.toMul)
  map_add' a b := by
    let c := jinPullRead N p n u v sq hn
    have add (x y : fieldSource L ⟶ X) : c (x*y) = c x + c y := by
      apply Subtype.ext
      change (Additive.ofMul (ambientForgetPoint ((x*y) ≫ v)),Additive.ofMul ((x*y) ≫ u)) = _
      rw [MonObj.mul_comp,MonObj.mul_comp,ambientForgetPoint_mul]
      rfl
    have h : c.symm (a+b) = c.symm a*c.symm b := by
      apply c.injective
      rw [add,c.apply_symm_apply,c.apply_symm_apply,c.apply_symm_apply]
    change Additive.ofMul (ambientForgetPoint (c.symm (a+b) ≫ φ.hom)) = _
    rw [h,MonObj.mul_comp,ambientForgetPoint_mul]
    rfl

theorem jinReadComparisonOver (φ : X ≅ ambientBase Y L) [IsMonHom φ.hom]
    (r : Y ⟶ B) [IsMonHom r] (hover : φ.hom ≫ (F).map r = v)
    (x : nPullback N (jinReadProjection p)) :
    mapFieldPoints r (jinReadComparison N p n u v sq hn φ x) =
      nPullbackPr N (jinReadProjection p) x := by
  let c := jinPullRead N p n u v sq hn
  change Additive.ofMul (ambientForgetPoint (c.symm x ≫ φ.hom) ≫ r) = _
  rw [← jinReadBaseMap,Category.assoc,hover]
  exact congrArg (fun z : nPullback N (jinReadProjection p) => z.val.1) (c.apply_symm_apply x)
#print axioms jinReadComparison
#print axioms jinReadComparisonOver
end
end Q484.JointCrystal
