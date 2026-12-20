import Q484.JointCrystal.JinReadComparison
import Q484.JointCrystal.CurveComparisonPoints
import Q484.HeightComplex.MarkedSelfEquiv
import Q484.Curve.ModelBaseObject
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height Q484.Readout Q484.Curve
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X H : Over (Spec (.of L))} {Y B : Over (Spec (.of K))}
    [GrpObj X] [IsCommMonObj X] [GrpObj H] [IsCommMonObj H]
    [GrpObj Y] [IsCommMonObj Y] [GrpObj B] [IsCommMonObj B]
local notation "Pts" => Over.mk (fieldSpecMap K L)

def jinRowRead : fieldRows (ambientBase B L) L ≃+ schemePoints B Pts where
  toFun x := jinBaseRead ((markedSelfEquiv _).symm x).toMul
  invFun y := markedSelfEquiv _ (Additive.ofMul (jinBaseRead.symm y))
  left_inv x := by dsimp only; rw [Equiv.symm_apply_apply]; exact (markedSelfEquiv _).apply_symm_apply _
  right_inv y := by dsimp only; rw [AddEquiv.symm_apply_apply]; exact jinBaseRead.apply_symm_apply _
  map_add' x y := by
    rw [map_add]
    exact congrArg Additive.ofMul (ambientForgetPoint_mul _ _)

theorem jinSelfMap (u : X ⟶ H) [IsMonHom u] (x : fieldRows X L) :
    ((markedSelfEquiv H).symm (mapFieldPoints u x)).toMul =
    ((markedSelfEquiv X).symm x).toMul ≫ u := (Category.assoc (markedSelfInverse L) x.toMul u).symm

theorem jinRowRead_map (p : H ⟶ ambientBase B L) [IsMonHom p] (z : fieldRows H L) :
    jinRowRead (mapFieldPoints p z) = jinReadProjection p ((markedSelfEquiv H).symm z) :=
  congrArg jinBaseRead (jinSelfMap p z)

theorem jinRowRead_over (N : ℕ) (p : H ⟶ ambientBase B L) [IsMonHom p]
    (a : fieldRows (ambientBase B L) L) (z : fieldRows H L) (h : N • a = mapFieldPoints p z) :
    N • jinRowRead a = jinReadProjection p ((markedSelfEquiv H).symm z) := by
  exact ((map_nsmul (jinRowRead (B:=B) (L:=L)) a N).symm.trans
    (congrArg jinRowRead h)).trans (jinRowRead_map p z)

variable [Algebra.IsAlgebraic K L]
theorem jinComparisonRead (A : AbelianVariety K) (N : ℕ)
    (p : H ⟶ ambientBase A.variety L) [hp : IsMonHom p]
    (u : X ⟶ H) (v : X ⟶ ambientBase A.variety L) [IsMonHom u] [hv' : IsMonHom v]
    (sq : IsPullback u v p ((modelBaseObject A L).multiplication (N:ℤ)))
    (n : ambientBase A.variety L ⟶ ambientBase A.variety L)
    (sq' : IsPullback u v p n) (hn : ∀ y, jinBaseRead (y ≫ n) = N • jinBaseRead y)
    (φ : X ≅ ambientBase Y L) [IsMonHom φ.hom]
    (a : fieldRows (ambientBase A.variety L) L) (z : fieldRows H L) (h : N • a = mapFieldPoints p z) :
    jinRowRead (curveComparisonPoints (modelBaseObject A L) N p u v sq φ
      (baerPoint N _ a z h)) =
    jinReadComparison N p n u v sq' hn φ
      (baerPoint N _ (jinRowRead a) ((markedSelfEquiv H).symm z) (jinRowRead_over N p a z h)) := by
  letI := curve_multiply_hom (modelBaseObject A L) N
  let c := curveMultiplyPoints (modelBaseObject A L) N p u v sq
  let d := jinPullRead N p n u v sq' hn
  let x := c.symm (baerPoint N _ a z h)
  have hx : c x = baerPoint N _ a z h := c.apply_symm_apply _
  have hv : mapFieldPoints v x = a := congrArg (fun t => t.val.1) hx
  have hu : mapFieldPoints u x = z := congrArg (fun t => t.val.2) hx
  have eq : d ((markedSelfEquiv X).symm x).toMul =
      baerPoint N _ (jinRowRead a) ((markedSelfEquiv H).symm z) (jinRowRead_over N p a z h) := by
    apply Subtype.ext
    apply Prod.ext
    · exact (jinRowRead_map v x).symm.trans (congrArg jinRowRead hv)
    · apply Additive.toMul.injective
      exact (jinSelfMap u x).symm.trans (congrArg (fun y => ((markedSelfEquiv H).symm y).toMul) hu)
  change jinRowRead (mapFieldPoints φ.hom x) = jinBaseRead (d.symm _ ≫ φ.hom)
  rw [← eq,d.symm_apply_apply]
  exact jinRowRead_map φ.hom x
#print axioms jinComparisonRead
end
end Q484.JointCrystal
