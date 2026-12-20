import Q484.HeightFull.ActualVectorAtlasGroupInstall
import Q484.HeightFull.ActualVectorAtlasGeometry
import Q484.HeightFull.ActualAffineCoordinatePowers
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 5400000
variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}}
variable (curve : Q484.Geometry.AbelianVariety K)
local notation "curve.variety₀" => curve.variety
variable (U V : curve.variety.left.Opens) (π : X ⟶ curve.variety.left)
local notation "I₀" => (U ⊓ V : curve.variety.left.Opens)
local notation "σ" => curve.variety.hom
local notation "μ₀" => (fst curve.variety curve.variety * snd curve.variety curve.variety).left
local notation "ν₀" => ((𝟙 curve.variety)⁻¹).left
local notation "CP₀" => Over.mk (Q484.Geometry.fieldSpecMap K ℂ)
theorem installOnCurve
    (d : Γ((I₀).toScheme,⊤))
    (i : 𝔸(Unit; U.toScheme) ⟶ X) (j : 𝔸(Unit; V.toScheme) ⟶ X)
    (hi : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π)
    (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π)
    (glue : picGeoGlueFirst U V ≫ i = second U V d ≫ j)
    {P Q : Type} (B : P → (pullback σ σ).Opens) (C : Q → (pullback σ σ).Opens)
    (cover : iSup (Sum.elim B C) = ⊤)
    (p : ∀ k, (B k).toScheme ⟶ U.toScheme) (q : ∀ l, (C l).toScheme ⟶ V.toScheme)
    (hp : ∀ k, p k ≫ U.ι = (B k).ι ≫ μ₀)
    (hq : ∀ l, q l ≫ V.ι = (C l).ι ≫ μ₀)
    (c : ∀ k, BaseCorrection U V σ (B k)) (e : ∀ l, BaseCorrection U V σ (C l))
    (left : ∀ k l (T : Scheme.{0}) (a : T ⟶ (B k).toScheme) (b : T ⟶ (B l).toScheme),
      a ≫ (B k).ι = b ≫ (B l).ι → Corrects d (c k) (c l) a b 0)
    (right : ∀ k l (T : Scheme.{0}) (a : T ⟶ (C k).toScheme) (b : T ⟶ (C l).toScheme),
      a ≫ (C k).ι = b ≫ (C l).ι → Corrects d (e k) (e l) a b 0)
    (cross : ∀ k l (T : Scheme.{0}) (a : T ⟶ (B k).toScheme) (b : T ⟶ (C l).toScheme),
      a ≫ (B k).ι = b ≫ (C l).ι → ∀ x : T ⟶ (I₀).toScheme,
      x ≫ (I₀).ι = (a ≫ p k) ≫ U.ι → Corrects d (c k) (e l) a b (x.appTop d)) 
    (nu : U.toScheme ⟶ U.toScheme) (nv : V.toScheme ⟶ V.toScheme)
    (ni : (I₀).toScheme ⟶ (I₀).toScheme)
    (hu : nu ≫ U.ι = U.ι ≫ ν₀) (hv : nv ≫ V.ι = V.ι ≫ ν₀)
    (hn : ni ≫ (I₀).ι = (I₀).ι ≫ ν₀) (hnn : ν₀ ≫ ν₀ = 𝟙 curve.variety.left)
    (hd : ni.appTop d = -d)
    (hcover : U ⊔ V = ⊤) 
    (o : Spec (.of K) ⟶ V.toScheme) (ho : o ≫ V.ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ curve.variety).left) :
    let Y := Over.mk (π ≫ σ)
    let data := fun (proj : Y ⟶ curve.variety) (u : 𝟙_ (Over (Spec (.of K))) ⟶ Y) (v : Y ⟶ Y) (w : Y ⊗ Y ⟶ Y) =>
      proj.left = π ∧ u.left = homOfVector o (fun _ : Unit => 0) ≫ j ∧
      v.left ≫ π = π ≫ ν₀ ∧ w ≫ proj = (fst Y Y ≫ proj) * (snd Y Y ≫ proj) ∧
      (    let B := π ⁻¹ᵁ U
    let C := π ⁻¹ᵁ V
    ∃ (p : B.toScheme ⟶ U.toScheme) (q : C.toScheme ⟶ V.toScheme),
      p ≫ U.ι = B.ι ≫ π ∧ q ≫ V.ι = C.ι ≫ π ∧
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
  intro Y data comm assoc unit opp
  have h := geometry curve hcover hi hj
  letI : Smooth π := h.1
  letI : Smooth Y.hom := inferInstanceAs (Smooth (π ≫ curve.variety.hom))
  letI : IsSeparated Y.hom := h.2.2.2.2.2.2.2
  obtain ⟨r,s,t⟩ := actualAffineCoordinatePowers Y
  letI := r
  letI := s
  letI := t
  letI := actualAffineCoordinateSmoothProduct curve.variety curve.variety
  exact installFive curve.variety U V π d i j hi hj glue B C cover p q hp hq
    c e left right cross nu nv ni hu hv hn hnn hd hcover o ho comm assoc unit opp

#print axioms installOnCurve
end
end Q484.HeightFull.ActualVectorAtlas

