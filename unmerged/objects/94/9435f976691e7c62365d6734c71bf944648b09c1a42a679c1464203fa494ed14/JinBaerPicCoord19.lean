import Q484.JointCrystal.JinBaerApply19
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height Q484.Readout Q484.HeightFull Q484.Mixed
open Q484.Projection.ProjectiveChart
attribute [local instance] curve_multiply_hom WindowTorus.group WindowTorus.comm
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {L : Type} [Field L]

set_option backward.isDefEq.respectTransparency false
attribute [local instance] ActionMilneModel.hinc
variable {H H₀ : Over (Spec (.of L))}
  [GrpObj H] [GrpObj H₀] [IsCommMonObj H₀]

theorem jinBaerPicCoord19 [Algebra L ℂ]
    {G₀ G X Y : Over (Spec (.of L))}
    [GrpObj G₀] [IsCommMonObj G₀] [GrpObj G] [IsCommMonObj G] [IsCommMonObj H] [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [IsCommMonObj Y] 
    (A : AbelianVariety L) (N : ℕ)
    (p₀ : G₀ ⟶ A.variety) (q₀ : H₀ ⟶ A.variety) [IsMonHom p₀] [IsMonHom q₀]
    (w₁ : G ⟶ G₀) (p : G ⟶ A.variety) [IsMonHom w₁] [IsMonHom p]
    (w₂ : H ⟶ H₀) (q : H ⟶ A.variety) [IsMonHom w₂] [IsMonHom q]
    (pg : IsPullback w₁ p p₀ (A.multiplication (N : ℤ)))
    (ph : IsPullback w₂ q q₀ (A.multiplication (N : ℤ)))
    (e : A.variety.left ⟶ space (Fin 3) L)
    {zG zH zY zR : schemePoints A.variety (Over.mk (fieldSpecMap L ℂ))}
    (mG : ActionMilneModel (C := A) p₀ e zG) (mH : ActionMilneModel (C := A) q₀ e zH)
    (sectionMap : A.variety ⟶ H₀) [IsMonHom sectionMap]
    (hs : sectionMap ≫ q₀ = A.multiplication (N : ℤ))
    (u : X ⟶ G) (v : X ⟶ H) [IsMonHom u] [IsMonHom v] (sq : IsPullback u v p q)
    (r : Y ⟶ A.variety) [IsMonHom r] (mY : ActionMilneModel (C := A) r e zY)
    {X₀ R₀ R : Over (Spec (.of L))}
    [GrpObj X₀] [IsCommMonObj X₀] [GrpObj R₀] [IsCommMonObj R₀] [GrpObj R] [IsCommMonObj R]
    (u₀ : X₀ ⟶ G₀) (v₀ : X₀ ⟶ H₀) [IsMonHom u₀] [IsMonHom v₀]
    (orig : IsPullback u₀ v₀ p₀ q₀)
    (pR : R₀ ⟶ A.variety) [IsMonHom pR] (mR : ActionMilneModel (C := A) pR e zR)
    (tensor : X₀ ⟶ R₀) (baseQ : tensor ≫ pR = u₀ ≫ p₀)
    (shift : ∀ U (x z : U ⟶ X₀) (a b : U ⟶ schemeTorus L Unit),
      z ≫ u₀ = a ≫ mG.inc → z ≫ v₀ = b ≫ mH.inc →
      (x*z) ≫ tensor = (x ≫ tensor) * ((a*b) ≫ (show schemeTorus L Unit ⟶ R₀ from mR.inc)))
    (norm : (1 : fieldSource L ⟶ X₀) ≫ tensor = 1)
    (w : R ⟶ R₀) (rR : R ⟶ A.variety) [IsMonHom w] [IsMonHom rR]
    (pr : IsPullback w rR pR (A.multiplication (N : ℤ)))
    (a : schemeTorus L Unit ⟶ G) (ha : a ≫ w₁ = mG.inc) (ha' : a ≫ p = 1)
    (i : schemeTorus L Unit ⟶ R) (hi : i ≫ w = mR.inc) (hi' : i ≫ rR = 1)
    (eG : G ≅ Y) (eR : R ≅ Y) (eg : eG.hom ≫ r = p) (er : eR.hom ≫ r = rR)
    (sg : ∀ U (x : U ⟶ G) (t : U ⟶ schemeTorus L Unit),
      (x * (t ≫ a)) ≫ eG.hom = (x ≫ eG.hom) * (t ≫ mY.inc))
    (sr : ∀ U (x : U ⟶ R) (t : U ⟶ schemeTorus L Unit),
      (x * (t ≫ i)) ≫ eR.hom = (x ≫ eR.hom) * (t ≫ mY.inc))
    (ng : (1 : fieldSource L ⟶ G) ≫ eG.hom = 1)
    (nr : (1 : fieldSource L ⟶ R) ≫ eR.hom = 1)
    :
    ∃ κ : (mapFieldPoints (L := L) q₀).ker ≃+ Additive Lˣ,
    (∀ a, (κ.symm a).val.toMul = schemeTorusPoints L L Unit (fun _ => a.toMul) ≫ mH.inc) ∧
    ∃ (_ : IsMonHom eG.hom) (_ : IsMonHom eR.hom),
    ∃ F : baerFibre (mapFieldPoints (L := L) p₀) (mapFieldPoints (L := L) q₀) →+ fieldRows R₀ L,
    ∃ overSum : ∀ z, mapFieldPoints pR (F z) = mapFieldPoints p₀ z.val.1,
    ∃ C : CurveBaerDiagram L (fieldRows Y L),
    ∃ δ : fieldRows A.variety L → fieldRows H₀ L → fieldRows Y L,
    (∀ b t (h : t - mapFieldPoints sectionMap b ∈ (mapFieldPoints (L := L) q₀).ker),
      δ b t = mapFieldPoints (show schemeTorus L Unit ⟶ Y from mY.inc)
        (entry75JinBaerTheta L (κ ⟨t - mapFieldPoints sectionMap b,h⟩))) ∧
    ∀ (base : fieldRows A.variety L) (z : baerFibre (mapFieldPoints (L := L) p₀) (mapFieldPoints (L := L) q₀))
      (h : N • base = mapFieldPoints p₀ z.val.1),
      C.Evaluates
        (curveComparisonPoints A N pR w rR pr eR
          (baerPoint N (mapFieldPoints pR) base (F z) (h.trans (overSum z).symm)))
        (curveComparisonPoints A N p₀ w₁ p pg eG
          (baerPoint N (mapFieldPoints p₀) base z.val.1 h))
        (δ base z.val.2) := by
  classical
  obtain ⟨κ,hκ,ig,ir,F,overSum,C,ev⟩ := entry75JinBaerPic A N p₀ q₀ w₁ p w₂ q pg ph e
    mG mH sectionMap hs u v sq r mY u₀ v₀ orig pR mR tensor baseQ shift norm w rR pr
    a ha ha' i hi hi' eG eR eg er sg sr ng nr
  let δ : fieldRows A.variety L → fieldRows H₀ L → fieldRows Y L := fun b t =>
    if h : t - mapFieldPoints sectionMap b ∈ (mapFieldPoints (L := L) q₀).ker then
      mapFieldPoints (show schemeTorus L Unit ⟶ Y from mY.inc)
        (entry75JinBaerTheta L (κ ⟨t - mapFieldPoints sectionMap b,h⟩))
    else 0
  refine ⟨κ,hκ,ig,ir,F,overSum,C,δ,?_,?_⟩
  · intro b t h
    exact dif_pos h
  intro base z h
  have hk : z.val.2 - mapFieldPoints sectionMap base ∈ (mapFieldPoints (L := L) q₀).ker := by
    change mapFieldPoints q₀ (z.val.2 - mapFieldPoints sectionMap base) = 0
    rw [map_sub,show mapFieldPoints q₀ (mapFieldPoints sectionMap base) = N • base by
      rw [← curve_multiply_points A N]
      change Additive.ofMul ((base.toMul ≫ sectionMap) ≫ q₀) = _
      rw [Category.assoc,hs]; rfl,h,z.property,sub_self]
  dsimp only [δ]
  rw [dif_pos hk]
  exact ev base z h

#print axioms jinBaerPicCoord19
end Q484.JointCrystal
