import Q484.HeightFull.ActualVectorAtlasGroupReal
import Q484.HeightFull.ActualPolarLawParam
open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
section
variable {S D : Scheme.{0}} {U V : S.Opens} {K : Type} [Field K] [Algebra K ℂ]
variable {B C : D.Opens} {f g : D ⟶ S}
set_option quotPrecheck false
local notation "Z₀" => Spec (.of ℂ)
def OnPatch (s : Γ(V.toScheme,⊤)) (sum : D ⟶ S) (test : (Z₀ ⟶ D) → Prop)
    (m : (Z₀ ⟶ D) → ℂ) (c : Correction U V (𝟙 S) f g B) (p : Input U V B.toScheme) : Prop :=
  let param := polarCoordinate (V := V) s
  ∀ w : Z₀ ⟶ B.toScheme, test (w ≫ B.ι) →
    (Scheme.ΓSpecIso (.of ℂ)).hom (w.appTop c.value) =
      -m (w ≫ B.ι) + polarShift p (param ((w ≫ B.ι) ≫ sum))⁻¹ -
      polarShift c.first (param (((w ≫ B.ι) ≫ f) ≫ 𝟙 S))⁻¹ -
      polarShift c.secondInput (param (((w ≫ B.ι) ≫ g) ≫ 𝟙 S))⁻¹

def MeetTest (base : D ⟶ Spec (.of K)) (test : (Z₀ ⟶ D) → Prop) (B C : D.Opens) :=
  ComplexTest (fun w : Over.mk (Q484.Geometry.fieldSpecMap K ℂ) ⟶
    Over.mk ((B ⊓ C : D.Opens).ι ≫ base) => test (w.left ≫ (B ⊓ C : D.Opens).ι))

theorem sharedMeet [IsReduced D] (base : D ⟶ Spec (.of K))
    (d : Γ((U ⊓ V : S.Opens).toScheme,⊤)) (s : Γ(V.toScheme,⊤))
    (hd : d * (S.homOfLE (show U ⊓ V ≤ V from inf_le_right)).appTop s = 1)
    (sum : D ⟶ S) (test : (Z₀ ⟶ D) → Prop) (m : (Z₀ ⟶ D) → ℂ)
    (c : Correction U V (𝟙 S) f g B) (e : Correction U V (𝟙 S) f g C)
    (p : Input U V B.toScheme) (q : Input U V C.toScheme)
    (hp : foot U V p = B.ι ≫ sum) (hq : foot U V q = C.ι ≫ sum)
    (hn : MeetTest base test B C) (l : OnPatch s sum test m c p) (r : OnPatch s sum test m e q) :
    ∀ {T : Scheme.{0}} (a : T ⟶ B.toScheme) (b : T ⟶ C.toScheme),
      a ≫ B.ι = b ≫ C.ι → ∀ t : Γ(T,⊤),
      transition U V d (restrictInput U V a p) (restrictInput U V b q) t →
      Corrects d c e a b t := by
  letI : IsReduced (Over.mk ((B ⊓ C : D.Opens).ι ≫ base)).left :=
    inferInstanceAs (IsReduced (B ⊓ C : D.Opens).toScheme)
  intro T a b h t ht
  exact polarLawShared ((B ⊓ C : D.Opens).ι ≫ base) d _ (Scheme.homOfLE_ι _ inf_le_right)
    s hd c e _ _ (Scheme.homOfLE_ι _ inf_le_left) (Scheme.homOfLE_ι _ inf_le_right)
    p q sum hp hq test hn m _ (polarCoordinate_read (V := V) s) l r a b h t ht
end
end Q484.HeightFull.ActualVectorAtlas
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
include rep in
theorem installShared (he : emb ≫ projection (Fin 3) K = curve.variety.hom)
    (d : Γ((I₀).toScheme,⊤))
    (hd : d * (curve.variety.left.homOfLE (show I₀ ≤ actionPolarOpen emb b from inf_le_right)).appTop (actionPolarParam emb b) = 1)
    (i : 𝔸(Unit; (emb ⁻¹ᵁ U K 2).toScheme) ⟶ X) (j : 𝔸(Unit; (actionPolarOpen emb b).toScheme) ⟶ X)
    (hi : IsPullback (𝔸(Unit; (emb ⁻¹ᵁ U K 2).toScheme) ↘ (emb ⁻¹ᵁ U K 2).toScheme) i (emb ⁻¹ᵁ U K 2).ι π)
    (hj : IsPullback (𝔸(Unit; (actionPolarOpen emb b).toScheme) ↘ (actionPolarOpen emb b).toScheme) j (actionPolarOpen emb b).ι π)
    (glue : picGeoGlueFirst (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) ≫ i = second (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) d ≫ j)
    {P Q : Type} (B : P → (pullback σ σ).Opens) (C : Q → (pullback σ σ).Opens)
    (cover : iSup (Sum.elim B C) = ⊤)
    (p : ∀ k, (B k).toScheme ⟶ (emb ⁻¹ᵁ U K 2).toScheme) (q : ∀ l, (C l).toScheme ⟶ (actionPolarOpen emb b).toScheme)
    (hp : ∀ k, p k ≫ (emb ⁻¹ᵁ U K 2).ι = (B k).ι ≫ μ₀)
    (hq : ∀ l, q l ≫ (actionPolarOpen emb b).ι = (C l).ι ≫ μ₀)
    (c : ∀ k, BaseCorrection (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) σ (B k)) (e : ∀ l, BaseCorrection (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) σ (C l))
    (test : (Spec (.of ℂ) ⟶ pullback σ σ) → Prop)
    (m : (Spec (.of ℂ) ⟶ pullback σ σ) → ℂ)
    (lawU : ∀ k, OnPatch (actionPolarParam emb b) μ₀ test m (c k) (.inl (p k)))
    (lawV : ∀ k, OnPatch (actionPolarParam emb b) μ₀ test m (e k) (.inr (q k)))
    (hn : ∀ k l, MeetTest (pullback.fst σ σ ≫ σ) test (Sum.elim B C k) (Sum.elim B C l))
    (hcover : (emb ⁻¹ᵁ U K 2) ⊔ (actionPolarOpen emb b) = ⊤) 
    (o : Spec (.of K) ⟶ (actionPolarOpen emb b).toScheme) (ho : o ≫ (actionPolarOpen emb b).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ curve.variety).left) :
    let neg := actualAtlasNeg emb b u rep he d hd
    let nu := neg.choose
    let nv := neg.choose_spec.choose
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
    (∀ (proj : Y ⟶ curve.variety) (u : 𝟙_ (Over (Spec (.of K))) ⟶ Y) (v : Y ⟶ Y) (w : Y ⊗ Y ⟶ Y), data proj u v w →
      ComplexTest (fun t : CP₀ ⟶ Y ⊗ Y =>
        plus w (t ≫ fst Y Y) (t ≫ snd Y Y) = plus w (t ≫ snd Y Y) (t ≫ fst Y Y))) →
    (∀ (proj : Y ⟶ curve.variety) (u : 𝟙_ (Over (Spec (.of K))) ⟶ Y) (v : Y ⟶ Y) (w : Y ⊗ Y ⟶ Y), data proj u v w →
      ComplexTest (fun t : CP₀ ⟶ (Y ⊗ Y) ⊗ Y =>
        let x := t ≫ fst (Y ⊗ Y) Y ≫ fst Y Y
        let y := t ≫ fst (Y ⊗ Y) Y ≫ snd Y Y
        let z := t ≫ snd (Y ⊗ Y) Y
        plus w (plus w x y) z = plus w x (plus w y z))) →
    (∀ (proj : Y ⟶ curve.variety) (u : 𝟙_ (Over (Spec (.of K))) ⟶ Y) (v : Y ⟶ Y) (w : Y ⊗ Y ⟶ Y), data proj u v w →
      ComplexTest (fun t : CP₀ ⟶ Y => plus w (toUnit CP₀ ≫ u) t = t)) →
    (∀ (proj : Y ⟶ curve.variety) (u : 𝟙_ (Over (Spec (.of K))) ⟶ Y) (v : Y ⟶ Y) (w : Y ⊗ Y ⟶ Y), data proj u v w →
      ComplexTest (fun t : CP₀ ⟶ Y => plus w t (t ≫ v) = toUnit CP₀ ≫ u)) →
    ∃ (proj : Y ⟶ curve.variety) (u : 𝟙_ (Over (Spec (.of K))) ⟶ Y) (v : Y ⟶ Y) (w : Y ⊗ Y ⟶ Y), data proj u v w ∧
      ∃ (_ : GrpObj Y) (_ : IsCommMonObj Y), IsMonHom proj ∧
        (∀ (T : Over (Spec (.of K))) (x y : T ⟶ Y), x * y = plus w x y) ∧
        (∀ (T : Over (Spec (.of K))) (x : T ⟶ Y), x⁻¹ = x ≫ v) ∧
        (∀ (T : Over (Spec (.of K))), (1 : T ⟶ Y) = toUnit T ≫ u) := by
  haveI : IsReduced (pullback σ σ : Scheme) := (actualAffineCoordinatePowers curve.variety).2.1
  refine installReal emb b u rep π he d hd i j hi hj glue B C cover p q hp hq c e ?_ ?_ ?_ hcover o ho
  · intro k l T a t h
    exact sharedMeet (pullback.fst σ σ ≫ σ) d _ hd μ₀ test m (c k) (c l)
      (.inl (p k)) (.inl (p l)) (hp k) (hp l) (hn (.inl k) (.inl l)) (lawU k) (lawU l) a t h 0 rfl
  · intro k l T a t h
    exact sharedMeet (pullback.fst σ σ ≫ σ) d _ hd μ₀ test m (e k) (e l)
      (.inr (q k)) (.inr (q l)) (hq k) (hq l) (hn (.inr k) (.inr l)) (lawV k) (lawV l) a t h 0 rfl
  · intro k l T a t h x hx
    refine sharedMeet (pullback.fst σ σ ≫ σ) d _ hd μ₀ test m (c k) (e l)
      (.inl (p k)) (.inr (q l)) (hp k) (hq l) (hn (.inl k) (.inr l)) (lawU k) (lawV l) a t h _
      ⟨x,hx,?_,rfl⟩
    rw [hx,Category.assoc,hp,← Category.assoc,h,Category.assoc,Category.assoc,hq]
#print axioms installShared
end
end Q484.HeightFull.ActualVectorAtlas


