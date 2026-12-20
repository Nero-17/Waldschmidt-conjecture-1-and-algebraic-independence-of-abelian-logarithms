import Q484.JointCrystal.JinBaerPicCoord19
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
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

open Q484.Curve
theorem jinBaerPicApply19 [Algebra L ℂ] {K : Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L]
    {G₀ G X : Over (Spec (.of L))} {Y : Over (Spec (.of K))}
    [GrpObj G₀] [IsCommMonObj G₀] [GrpObj G] [IsCommMonObj G] [IsCommMonObj H] [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [IsCommMonObj Y] 
    (A : AbelianVariety K) (N : ℕ)
    (p₀ : G₀ ⟶ (ambientBase A.variety L)) (q₀ : H₀ ⟶ (ambientBase A.variety L)) [IsMonHom p₀] [IsMonHom q₀]
    (w₁ : G ⟶ G₀) (p : G ⟶ (ambientBase A.variety L)) [IsMonHom w₁] [IsMonHom p]
    (w₂ : H ⟶ H₀) (q : H ⟶ (ambientBase A.variety L)) [IsMonHom w₂] [IsMonHom q]
    (pg : IsPullback w₁ p p₀ ((modelBaseObject A L).multiplication (N : ℤ)))
    (ph : IsPullback w₂ q q₀ ((modelBaseObject A L).multiplication (N : ℤ)))
    (e : (ambientBase A.variety L).left ⟶ space (Fin 3) L)
    {zG zH zY zR : schemePoints (ambientBase A.variety L) (Over.mk (fieldSpecMap L ℂ))}
    (mG : ActionMilneModel (C := modelBaseObject A L) p₀ e zG) (mH : ActionMilneModel (C := modelBaseObject A L) q₀ e zH)
    (sectionMap : (ambientBase A.variety L) ⟶ H₀) [IsMonHom sectionMap]
    (hs : sectionMap ≫ q₀ = (modelBaseObject A L).multiplication (N : ℤ))
    (u : X ⟶ G) (v : X ⟶ H) [IsMonHom u] [IsMonHom v] (sq : IsPullback u v p q)
    (r : ambientBase Y L ⟶ (ambientBase A.variety L)) [IsMonHom r] (mY : ActionMilneModel (C := modelBaseObject A L) r e zY)
    {X₀ R₀ R : Over (Spec (.of L))}
    [GrpObj X₀] [IsCommMonObj X₀] [GrpObj R₀] [IsCommMonObj R₀] [GrpObj R] [IsCommMonObj R]
    (u₀ : X₀ ⟶ G₀) (v₀ : X₀ ⟶ H₀) [IsMonHom u₀] [IsMonHom v₀]
    (orig : IsPullback u₀ v₀ p₀ q₀)
    (pR : R₀ ⟶ (ambientBase A.variety L)) [IsMonHom pR] (mR : ActionMilneModel (C := modelBaseObject A L) pR e zR)
    (tensor : X₀ ⟶ R₀) (baseQ : tensor ≫ pR = u₀ ≫ p₀)
    (shift : ∀ U (x z : U ⟶ X₀) (a b : U ⟶ schemeTorus L Unit),
      z ≫ u₀ = a ≫ mG.inc → z ≫ v₀ = b ≫ mH.inc →
      (x*z) ≫ tensor = (x ≫ tensor) * ((a*b) ≫ (show schemeTorus L Unit ⟶ R₀ from mR.inc)))
    (norm : (1 : fieldSource L ⟶ X₀) ≫ tensor = 1)
    (w : R ⟶ R₀) (rR : R ⟶ (ambientBase A.variety L)) [IsMonHom w] [IsMonHom rR]
    (pr : IsPullback w rR pR ((modelBaseObject A L).multiplication (N : ℤ)))
    (a : schemeTorus L Unit ⟶ G) (ha : a ≫ w₁ = mG.inc) (ha' : a ≫ p = 1)
    (i : schemeTorus L Unit ⟶ R) (hi : i ≫ w = mR.inc) (hi' : i ≫ rR = 1)
    (eG : G ≅ ambientBase Y L) (eR : R ≅ ambientBase Y L) (eg : eG.hom ≫ r = p) (er : eR.hom ≫ r = rR)
    (sg : ∀ U (x : U ⟶ G) (t : U ⟶ schemeTorus L Unit),
      (x * (t ≫ a)) ≫ eG.hom = (x ≫ eG.hom) * (t ≫ mY.inc))
    (sr : ∀ U (x : U ⟶ R) (t : U ⟶ schemeTorus L Unit),
      (x * (t ≫ i)) ≫ eR.hom = (x ≫ eR.hom) * (t ≫ mY.inc))
    (ng : (1 : fieldSource L ⟶ G) ≫ eG.hom = 1)
    (nr : (1 : fieldSource L ⟶ R) ≫ eR.hom = 1)
    (pg' : IsPullback w₁ p p₀ ((Over.pullback (fieldSpecMap K L)).map (A.multiplication (N : ℤ))))
    (pr' : IsPullback w rR pR ((Over.pullback (fieldSpecMap K L)).map (A.multiplication (N : ℤ)))) :
    ∃ κ : (mapFieldPoints (L := L) q₀).ker ≃+ Additive Lˣ,
    (∀ a, (κ.symm a).val.toMul = schemeTorusPoints L L Unit (fun _ => a.toMul) ≫ mH.inc) ∧
    ∃ (_ : IsMonHom eG.hom) (_ : IsMonHom eR.hom),
    ∃ δ : fieldRows (ambientBase A.variety L) L → fieldRows H₀ L → fieldRows (ambientBase Y L) L,
    (∀ b t (h : t - mapFieldPoints sectionMap b ∈ (mapFieldPoints (L := L) q₀).ker),
      δ b t = mapFieldPoints (show schemeTorus L Unit ⟶ ambientBase Y L from mY.inc)
        (entry75JinBaerTheta L (κ ⟨t - mapFieldPoints sectionMap b,h⟩))) ∧
    ∃ f : baerFibre (jinReadProjection p₀)
        ((jinRowRead (B:=A.variety) (L:=L)).toAddMonoidHom.comp (mapFieldPoints q₀)) →+
        schemePoints R₀ (fieldSource L),
    ∃ hf : ∀ z, jinReadProjection pR (f z) = jinReadProjection p₀ z.val.1,
    ∀ a (z : baerFibre (jinReadProjection p₀)
        ((jinRowRead (B:=A.variety) (L:=L)).toAddMonoidHom.comp (mapFieldPoints q₀)))
        (h : N • a = jinReadProjection p₀ z.val.1),
      jinReadComparison N pR _ w rR pr' (jinReadMultiply A N) eR
        (baerPoint N _ a (f z) (h.trans (hf z).symm)) =
      jinReadComparison N p₀ _ w₁ p pg' (jinReadMultiply A N) eG
        (baerPoint N _ a z.val.1 h) +
      jinRowRead (δ ((jinRowRead (B:=A.variety) (L:=L)).symm a) z.val.2) := by
  obtain ⟨κ,hκ,ig,ir,F,overSum,C,δ,hδ,ev⟩ := jinBaerPicCoord19 (modelBaseObject A L) N
    p₀ q₀ w₁ p w₂ q pg ph e mG mH sectionMap hs u v sq r mY u₀ v₀ orig pR mR
    tensor baseQ shift norm w rR pr a ha ha' i hi hi' eG eR eg er sg sr ng nr
  exact ⟨κ,hκ,ig,ir,δ,hδ,jinBaerApply19 A N p₀ q₀ pR w₁ p pg pg' eG w rR pr pr' eR F overSum C δ ev⟩
#print axioms jinBaerPicApply19
end Q484.JointCrystal
