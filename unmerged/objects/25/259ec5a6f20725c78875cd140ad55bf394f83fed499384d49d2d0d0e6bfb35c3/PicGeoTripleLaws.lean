import Q484.HeightFull.PicGeoGlueCompose
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry
variable {S : Scheme} {J : Type}

private theorem picGeoTripleReverse (A B C : S.Opens) (e : A = B) (h : A ≤ C)
    (u : Γ(A.toScheme, ⊤)ˣ) (v : Γ(B.toScheme, ⊤)ˣ)
    (law : ∀ (x : A.toScheme ⟶ A.toScheme) (y : A.toScheme ⟶ C.toScheme)
      (z : A.toScheme ⟶ B.toScheme), x ≫ A.ι = y ≫ C.ι → z ≫ B.ι = x ≫ A.ι →
        z.appTop v.val * x.appTop u.val = y.appTop 1) :
    v = (e ▸ u⁻¹ : Γ(B.toScheme, ⊤)ˣ) := by
  subst B
  have g := law (𝟙 _) (S.homOfLE h) (𝟙 _) (by rw [Category.id_comp, Scheme.homOfLE_ι]) rfl
  rw [Scheme.Hom.id_appTop, map_one] at g
  have a : v * u = 1 := Units.ext g
  exact (mul_right_cancel (a.trans (inv_mul_cancel u).symm))

variable (U : J → S.Opens)
    (w : ∀ i j, Γ((U i ⊓ U j : S.Opens).toScheme, ⊤)ˣ)
    (law : ∀ i j k, PicGeoUnitTriple (U i) (U j) (U k) (w i j) (w i k) (w j k))
include law

theorem picGeoTripleDiag : ∀ i, w i i = 1 := by
  intro i
  have g := law i i i (𝟙 _) (𝟙 _) (𝟙 _) rfl rfl
  rw [Scheme.Hom.id_appTop] at g
  have a : w i i * w i i = w i i := Units.ext g
  exact mul_right_cancel (a.trans (one_mul (w i i)).symm)

theorem picGeoTripleInv : ∀ i j, w j i = (inf_comm (U i) (U j) ▸ (w i j)⁻¹ :
    Γ((U j ⊓ U i : S.Opens).toScheme, ⊤)ˣ) := by
  intro i j
  refine picGeoTripleReverse _ _ (U i ⊓ U i) (inf_comm (U i) (U j))
    (le_inf inf_le_left inf_le_left) (w i j) (w j i) ?_
  intro x y z h k
  have g := law i j i x y z h k
  rw [picGeoTripleDiag U w law i, Units.val_one] at g
  exact g

#print axioms picGeoTripleDiag
#print axioms picGeoTripleInv
end Q484.HeightFull
