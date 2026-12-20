import Q484.HeightFull.VectorProductConstant
import Q484.HeightFull.PicGeoGlueNat
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K]

theorem picGeoConstantPower (C : AbelianVariety K) {I : Type} [Fintype I]
    (F : ∀ X : Over (Spec (.of K)), (I → (X ⟶ C.variety)) → Γ(X.left, ⊤)ˣ)
    (nat : ∀ (X Y : Over (Spec (.of K))) (g : Y ⟶ X) (a : I → (X ⟶ C.variety)), F Y (fun i => g ≫ a i) = picGeoGlueUnit g.left (F X a))
    (X : Over (Spec (.of K))) (a : I → (X ⟶ C.variety)) :
    F X a = picGeoGlueUnit X.hom (F (Over.mk (𝟙 (Spec (.of K)))) (fun _ => 1)) := by
  obtain ⟨P,π,_,⟨lim⟩⟩ := Q484.Curve.existsAbelianFamily (fun _ : I => C)
  obtain ⟨k,hk⟩ := P.global_constant (F P.variety π).val
  have eq (Y : Over (Spec (.of K))) (b : I → (Y ⟶ C.variety)) :
      (F Y b).val = baseConstant Y k := by
    let g := Fan.IsLimit.lift lim b
    have hg : (fun i => g ≫ π i) = b := funext (Fan.IsLimit.fac lim b)
    have hn := nat P.variety Y g π
    rw [hg] at hn
    rw [hn]
    change g.left.appTop (F P.variety π).val = _
    rw [hk]
    change (g.left ≫ P.variety.hom).appTop ((Scheme.ΓSpecIso (.of K)).inv k) = _
    have hw : g.left ≫ P.variety.hom = Y.hom := Over.w g
    exact congrArg (fun t : Y.left ⟶ Spec (.of K) =>
      t.appTop ((Scheme.ΓSpecIso (.of K)).inv k)) hw
  let B := Over.mk (𝟙 (Spec (.of K)))
  let h : X ⟶ B := Over.homMk X.hom (Category.comp_id _)
  exact (Units.ext ((eq X a).trans (eq X (fun i => h ≫ (1 : B ⟶ C.variety))).symm)).trans
    (nat B X h (fun _ => 1))

theorem picGeoConstantTwo (C : AbelianVariety K)
    (F : ∀ X : Over (Spec (.of K)), (X ⟶ C.variety) → (X ⟶ C.variety) → Γ(X.left, ⊤)ˣ)
    (nat : ∀ (X Y : Over (Spec (.of K))) (g : Y ⟶ X) (a b : X ⟶ C.variety), F Y (g ≫ a) (g ≫ b) = picGeoGlueUnit g.left (F X a b))
    (norm : F (Over.mk (𝟙 (Spec (.of K)))) 1 1 = 1)
    (X : Over (Spec (.of K))) (a b : X ⟶ C.variety) : F X a b = 1 := by
  have h := picGeoConstantPower C (I:=Bool) (fun Y p => F Y (p false) (p true))
    (fun Y Z g p => nat Y Z g (p false) (p true)) X (fun i => if i then b else a)
  change F X a b = picGeoGlueUnit X.hom (F (Over.mk (𝟙 (Spec (.of K)))) 1 1) at h
  rw [h,norm,map_one]

theorem picGeoConstantThree (C : AbelianVariety K)
    (F : ∀ X : Over (Spec (.of K)), (X ⟶ C.variety) → (X ⟶ C.variety) →
      (X ⟶ C.variety) → Γ(X.left, ⊤)ˣ)
    (nat : ∀ (X Y : Over (Spec (.of K))) (g : Y ⟶ X) (a b c : X ⟶ C.variety),
      F Y (g ≫ a) (g ≫ b) (g ≫ c) = picGeoGlueUnit g.left (F X a b c))
    (norm : F (Over.mk (𝟙 (Spec (.of K)))) 1 1 1 = 1)
    (X : Over (Spec (.of K))) (a b c : X ⟶ C.variety) : F X a b c = 1 := by
  have h := picGeoConstantPower C (I:=Fin 3) (fun Y p => F Y (p 0) (p 1) (p 2))
    (fun Y Z g p => nat Y Z g (p 0) (p 1) (p 2)) X ![a,b,c]
  change F X a b c = picGeoGlueUnit X.hom (F (Over.mk (𝟙 (Spec (.of K)))) 1 1 1) at h
  rw [h,norm,map_one]

#print axioms picGeoConstantPower
#print axioms picGeoConstantTwo
#print axioms picGeoConstantThree
end Q484.HeightFull

