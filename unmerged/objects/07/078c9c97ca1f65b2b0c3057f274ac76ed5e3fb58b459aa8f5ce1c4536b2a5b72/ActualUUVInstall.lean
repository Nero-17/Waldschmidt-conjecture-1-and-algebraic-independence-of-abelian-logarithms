import Q484.HeightFull.ActualUUVOrigin
import Q484.HeightFull.ActualUUVAll
import Q484.HeightFull.ActualComplexTestBasic
import Q484.HeightFull.ActualVectorAtlasGroupPolar
import Q484.HeightFull.ActualPolarCoverFiveJoin
open NumberField Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 5400000
variable {K : Type} [Field K] [Algebra K ℂ] {curve : AbelianVariety K}
    (emb : curve.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion emb] (b : K)
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : curve.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : curve.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ emb) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ emb) i hi j)



variable {X : Scheme.{0}} (π : X ⟶ curve.variety.left)
local notation "I₀" => ((emb ⁻¹ᵁ U K 2) ⊓ (actionPolarOpen emb b) : curve.variety.left.Opens)
local notation "σ" => curve.variety.hom
local notation "μ₀" => (fst curve.variety curve.variety * snd curve.variety curve.variety).left
local notation "ν₀" => ((𝟙 curve.variety)⁻¹).left
local notation "CP₀" => Over.mk (Q484.Geometry.fieldSpecMap K ℂ)

set_option backward.isDefEq.respectTransparency false
local notation "U₁" => (emb ⁻¹ᵁ U K 2)
local notation "V₁" => (actionPolarOpen emb b)
local notation "F₁" => pullback.fst σ σ
local notation "F₂" => pullback.snd σ σ

theorem inverseUUVInstallCover (B L : (pullback σ σ).Opens)
    (hl : (F₁ ⁻¹ᵁ U₁) ⊓ (F₂ ⁻¹ᵁ U₁) ⊓ (μ₀ ⁻¹ᵁ V₁) ≤ L)
    (h : L.toScheme ⟶ (V₁).toScheme) (hh : h ≫ (V₁).ι = L.ι ≫ μ₀)
    (o : (CP₀).left ⟶ (V₁).toScheme) (origin : o ≫ (V₁).ι = (1 : CP₀ ⟶ curve.variety).left)
    (hs : o.appTop (actionPolarParam emb b) = 0)
    (D : Γ(L.toScheme,⊤))
    (unit : ∀ φ : Γ(L.toScheme,⊤) →+* ℂ, φ (h.appTop (actionPolarParam emb b)) = 0 → φ D = 1)
    (basic : ∀ t : L.toScheme, t ∈ L.toScheme.basicOpen D → L.ι t ∈ B)
    (aff : ∀ P : curve.pointsOver ℂ, P ≠ 0 → P.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₁)
    (P Q : curve.pointsOver ℂ) (hp : P ≠ 0) (hq : Q ≠ 0) (eq : P + Q = 0) :
    polarPairIn (A := curve) B P Q := by
  apply polarPairInOfMem (A := curve)
  apply inverseUUVAll (A:=curve.variety) U₁ V₁ L B hl h hh o origin _ hs D unit basic
    (CartesianMonoidalCategory.lift P.toMul Q.toMul)
  · rw [lift_fst]; exact aff P hp
  · rw [lift_snd]; exact aff Q hq
  · rw [lift_fst,lift_snd]
    exact congrArg Additive.toMul eq

#print axioms inverseUUVInstallCover

theorem inverseUUVInstall [Smooth π] [LocallyOfFiniteType (π ≫ σ)]
    (i : 𝔸(Unit; (U₁).toScheme) ⟶ X) (j : 𝔸(Unit; (V₁).toScheme) ⟶ X)
    (hi : IsPullback (𝔸(Unit; (U₁).toScheme) ↘ (U₁).toScheme) i (U₁).ι π)
    (hj : IsPullback (𝔸(Unit; (V₁).toScheme) ↘ (V₁).toScheme) j (V₁).ι π)
    {P Q : Type} (B : P → (pullback σ σ).Opens) (C : Q → (pullback σ σ).Opens)
    (p : ∀ k, (B k).toScheme ⟶ (emb ⁻¹ᵁ U K 2).toScheme) (q : ∀ l, (C l).toScheme ⟶ (actionPolarOpen emb b).toScheme)
    (c : ∀ k, BaseCorrection (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) σ (B k)) (e : ∀ l, BaseCorrection (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) σ (C l))

    (uuv : Q) (nu : (U₁).toScheme ⟶ (U₁).toScheme) (nv : (V₁).toScheme ⟶ (V₁).toScheme)
    (o : Spec (.of K) ⟶ (V₁).toScheme)
    (origin : fieldSpecMap K ℂ ≫ o ≫ (V₁).ι = (1 : CP₀ ⟶ curve.variety).left)
    (hs : (fieldSpecMap K ℂ ≫ o).appTop (actionPolarParam emb b) = 0)
    (dense : Dense (U₁ : Set curve.variety.left))
    (neg : ∀ y : CP₀ ⟶ curve.variety, y.left (⊥ : PrimeSpectrum ℂ) ∈ U₁ →
      (y⁻¹).left (⊥ : PrimeSpectrum ℂ) ∈ U₁)
    (L : (pullback σ σ).Opens) (hl : (F₁ ⁻¹ᵁ U₁) ⊓ (F₂ ⁻¹ᵁ U₁) ⊓ (μ₀ ⁻¹ᵁ V₁) ≤ L)
    (h : L.toScheme ⟶ (V₁).toScheme) (hh : h ≫ (V₁).ι = L.ι ≫ μ₀)
    (D : Γ(L.toScheme,⊤))
    (unit : ∀ φ : Γ(L.toScheme,⊤) →+* ℂ, φ (h.appTop (actionPolarParam emb b)) = 0 → φ D = 1)
    (basic : ∀ t : L.toScheme, t ∈ L.toScheme.basicOpen D → L.ι t ∈ C uuv)
    (k : (C uuv).toScheme ⟶ L.toScheme) (hq : q uuv = k ≫ h)
    (f g : (C uuv).toScheme ⟶ (U₁).toScheme)
    (hf : (e uuv).first = .inl f) (hg : (e uuv).secondInput = .inl g)
    (zero : ∀ r : (CP₀).left ⟶ (C uuv).toScheme,
      (r ≫ k).appTop (h.appTop (actionPolarParam emb b)) = 0 → r.appTop (e uuv).value = 0) :
    let Y := Over.mk (π ≫ σ)
    let data := fun (proj : Y ⟶ curve.variety) (u : 𝟙_ (Over (Spec (.of K))) ⟶ Y) (v : Y ⟶ Y) (w : Y ⊗ Y ⟶ Y) =>
      proj.left = π ∧ u.left = homOfVector o (fun _ : Unit => 0) ≫ j ∧
      v.left ≫ π = π ≫ ν₀ ∧ w ≫ proj = (fst Y Y ≫ proj) * (snd Y Y ≫ proj) ∧
      (    let B := π ⁻¹ᵁ (emb ⁻¹ᵁ U K 2)
    let C := π ⁻¹ᵁ (actionPolarOpen emb b)
    ∃ (p : B.toScheme ⟶ (emb ⁻¹ᵁ U K 2).toScheme) (q : C.toScheme ⟶ (actionPolarOpen emb b).toScheme),
      p ≫ (emb ⁻¹ᵁ U K 2).ι = B.ι ≫ π ∧ q ≫ (actionPolarOpen emb b).ι = C.ι ≫ π ∧
    ∃ (z : Γ(B.toScheme,⊤)) (w : Γ(C.toScheme,⊤)),
      
      (∀ {T : Scheme.{0}} (a : T ⟶ B.toScheme),
        homOfVector (a ≫ p) (fun _ : Unit => a.appTop z) ≫ i = a ≫ B.ι) ∧
      (∀ {T : Scheme.{0}} (a : T ⟶ C.toScheme),
        homOfVector (a ≫ q) (fun _ : Unit => a.appTop w) ≫ j = a ≫ C.ι) ∧
      B.ι ≫ v.left = homOfVector (p ≫ nu) (fun _ : Unit => -z) ≫ i ∧
      C.ι ≫ v.left = homOfVector (q ≫ nv) (fun _ : Unit => -w) ≫ j) ∧
      (∀ k, ∃ z, Computes i j (pullCorrection π σ (L := (pairBase π σ) ⁻¹ᵁ B k) (c k)
        (IsOpenImmersion.lift (B k).ι (((pairBase π σ) ⁻¹ᵁ B k).ι ≫ pairBase π σ)
          (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property))
          (IsOpenImmersion.lift_fac _ _ _)) z ∧
        ((pairBase π σ) ⁻¹ᵁ B k).ι ≫ w.left =
          homOfVector ((IsOpenImmersion.lift (B k).ι (((pairBase π σ) ⁻¹ᵁ B k).ι ≫ pairBase π σ)
          (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property)) ≫ p k)
          (fun _ : Unit => z) ≫ i) ∧
      (∀ k, ∃ z, Computes i j (pullCorrection π σ (L := (pairBase π σ) ⁻¹ᵁ C k) (e k)
        (IsOpenImmersion.lift (C k).ι (((pairBase π σ) ⁻¹ᵁ C k).ι ≫ pairBase π σ)
          (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property))
          (IsOpenImmersion.lift_fac _ _ _)) z ∧
        ((pairBase π σ) ⁻¹ᵁ C k).ι ≫ w.left =
          homOfVector ((IsOpenImmersion.lift (C k).ι (((pairBase π σ) ⁻¹ᵁ C k).ι ≫ pairBase π σ)
          (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property)) ≫ q k)
          (fun _ : Unit => z) ≫ j)

    ∀ (proj : Y ⟶ curve.variety) (u : 𝟙_ (Over (Spec (.of K))) ⟶ Y)
      (v : Y ⟶ Y) (w : Y ⊗ Y ⟶ Y), data proj u v w →
      ComplexTest (fun t : CP₀ ⟶ Y => plus w t (t ≫ v) = toUnit CP₀ ≫ u) := by
  intro Y data proj u v w H
  haveI : Smooth proj.left := by rw [H.1]; infer_instance
  haveI : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType (π ≫ σ))
  have inv : v ≫ proj = proj⁻¹ := by
    apply Over.OverMorphism.ext
    change v.left ≫ proj.left = _
    have et : proj ≫ (𝟙 curve.variety)⁻¹ = proj⁻¹ := by rw [GrpObj.comp_inv,Category.comp_id]
    rw [← et]
    change v.left ≫ proj.left = proj.left ≫ ν₀
    rw [H.1,H.2.2.1]
  let J := pairBase π σ
  have j1 : J ≫ F₁ = (fst Y Y ≫ proj).left := by
    change J ≫ F₁ = (fst Y Y).left ≫ proj.left
    rw [H.1]
    exact pullback.lift_fst _ _ _
  have j2 : J ≫ F₂ = (snd Y Y ≫ proj).left := by
    change J ≫ F₂ = (snd Y Y).left ≫ proj.left
    rw [H.1]
    exact pullback.lift_snd _ _ _
  have je : J = (lift (fst Y Y ≫ proj) (snd Y Y ≫ proj)).left := by
    apply pullback.hom_ext
    · exact j1.trans (congrArg (fun z : Y ⊗ Y ⟶ curve.variety => z.left) (CartesianMonoidalCategory.lift_fst (fst Y Y ≫ proj) (snd Y Y ≫ proj))).symm
    · exact j2.trans (congrArg (fun z : Y ⊗ Y ⟶ curve.variety => z.left) (CartesianMonoidalCategory.lift_snd (fst Y Y ≫ proj) (snd Y Y ≫ proj))).symm
  have jm : J ≫ μ₀ = ((fst Y Y ≫ proj) * (snd Y Y ≫ proj)).left := by
    rw [je]
    exact congrArg (fun z : Y ⊗ Y ⟶ curve.variety => z.left) (show CartesianMonoidalCategory.lift (fst Y Y ≫ proj) (snd Y Y ≫ proj) ≫
      (fst curve.variety curve.variety * snd curve.variety curve.variety) = _ by
        rw [MonObj.comp_mul,lift_fst,lift_snd])
  have ho : (fieldSpecMap K ℂ ≫ o) ≫ (V₁).ι = (1 : CP₀ ⟶ curve.variety).left :=
    (Category.assoc _ _ _).trans origin
  have hd := inverseUUVBasicDense proj U₁ V₁ dense neg v inv J F₁ F₂ μ₀ j1 j2 jm
    L (C uuv) hl h hh _ ho _ hs D unit basic
  have he : homOfVector (fieldSpecMap K ℂ ≫ o) (fun _ : Unit => 0) ≫ j = (toUnit CP₀ ≫ u).left := by
    change _ = (toUnit CP₀).left ≫ u.left
    have ht : (toUnit CP₀).left = fieldSpecMap K ℂ := by
      have h₀ := Over.w (toUnit CP₀)
      change (toUnit CP₀).left ≫ 𝟙 _ = fieldSpecMap K ℂ at h₀
      rwa [Category.comp_id] at h₀
    rw [H.2.1,ht,← Category.assoc,pullCoord,map_zero]
  obtain ⟨a,_,_,_,t,_,readU,_,negU,_⟩ := H.2.2.2.2.1
  obtain ⟨z,hc,hm⟩ := H.2.2.2.2.2.2 uuv
  let R := J ⁻¹ᵁ C uuv
  let l := IsOpenImmersion.lift (C uuv).ι (R.ι ≫ J)
    (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property)
  have hlift : l ≫ (C uuv).ι = R.ι ≫ J := IsOpenImmersion.lift_fac _ _ _
  refine inverseUUVOrigin proj π H.1 i j hi hj u w v _ _ hs he nu a t readU negU R hd
    (pullCorrection π σ (L:=R) (e uuv) l hlift) (l ≫ f) (l ≫ g) (l ≫ q uuv) ?_ ?_
    l k h (e uuv).value ?_ rfl zero H.2.2.2.1 inv ho z hc hm
  · change restrictInput _ _ l (e uuv).first = _
    simp only [hf,restrictInput]
  · change restrictInput _ _ l (e uuv).secondInput = _
    simp only [hg,restrictInput]
  · rw [hq]

#print axioms inverseUUVInstall
end
end Q484.HeightFull.ActualVectorAtlas

