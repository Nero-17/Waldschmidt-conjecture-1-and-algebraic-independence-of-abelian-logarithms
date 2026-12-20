import Q484.HeightFull.ActualVectorAtlasGroupPolarCharts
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
def PolarData (he : emb ≫ projection (Fin 3) K = curve.variety.hom)
    (d : Γ((I₀).toScheme,⊤))
    (hd : d * (curve.variety.left.homOfLE (show I₀ ≤ actionPolarOpen emb b from inf_le_right)).appTop (actionPolarParam emb b) = 1)
    (i : 𝔸(Unit; (emb ⁻¹ᵁ U K 2).toScheme) ⟶ X) (j : 𝔸(Unit; (actionPolarOpen emb b).toScheme) ⟶ X)
    {P Q : Type} (B : P → (pullback σ σ).Opens) (C : Q → (pullback σ σ).Opens)
    (p : ∀ k, (B k).toScheme ⟶ (emb ⁻¹ᵁ U K 2).toScheme) (q : ∀ l, (C l).toScheme ⟶ (actionPolarOpen emb b).toScheme)
    (c : ∀ k, BaseCorrection (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) σ (B k)) (e : ∀ l, BaseCorrection (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) σ (C l))
    (o : Spec (.of K) ⟶ (actionPolarOpen emb b).toScheme) :=
    let neg := actualAtlasNeg emb b u rep he d hd
    let nu := neg.choose
    let nv := neg.choose_spec.choose
    let Y := Over.mk (π ≫ σ)
    fun (proj : Y ⟶ curve.variety) (u : 𝟙_ (Over (Spec (.of K))) ⟶ Y) (v : Y ⟶ Y) (w : Y ⊗ Y ⟶ Y) =>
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

def PolarComm (he : emb ≫ projection (Fin 3) K = curve.variety.hom)
    (d : Γ((I₀).toScheme,⊤))
    (hd : d * (curve.variety.left.homOfLE (show I₀ ≤ actionPolarOpen emb b from inf_le_right)).appTop (actionPolarParam emb b) = 1)
    (i : 𝔸(Unit; (emb ⁻¹ᵁ U K 2).toScheme) ⟶ X) (j : 𝔸(Unit; (actionPolarOpen emb b).toScheme) ⟶ X)
    {P Q : Type} (B : P → (pullback σ σ).Opens) (C : Q → (pullback σ σ).Opens)
    (p : ∀ k, (B k).toScheme ⟶ (emb ⁻¹ᵁ U K 2).toScheme) (q : ∀ l, (C l).toScheme ⟶ (actionPolarOpen emb b).toScheme)
    (c : ∀ k, BaseCorrection (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) σ (B k)) (e : ∀ l, BaseCorrection (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) σ (C l))
    (o : Spec (.of K) ⟶ (actionPolarOpen emb b).toScheme) :=
    let Y := Over.mk (π ≫ σ)
    let data := PolarData emb b u rep π he d hd i j B C p q c e o
    (∀ (proj : Y ⟶ curve.variety) (u : 𝟙_ (Over (Spec (.of K))) ⟶ Y) (v : Y ⟶ Y) (w : Y ⊗ Y ⟶ Y), data proj u v w →
      ComplexTest (fun t : CP₀ ⟶ Y ⊗ Y =>
        plus w (t ≫ fst Y Y) (t ≫ snd Y Y) = plus w (t ≫ snd Y Y) (t ≫ fst Y Y)))

def PolarAssocTest (he : emb ≫ projection (Fin 3) K = curve.variety.hom)
    (d : Γ((I₀).toScheme,⊤))
    (hd : d * (curve.variety.left.homOfLE (show I₀ ≤ actionPolarOpen emb b from inf_le_right)).appTop (actionPolarParam emb b) = 1)
    (i : 𝔸(Unit; (emb ⁻¹ᵁ U K 2).toScheme) ⟶ X) (j : 𝔸(Unit; (actionPolarOpen emb b).toScheme) ⟶ X)
    {P Q : Type} (B : P → (pullback σ σ).Opens) (C : Q → (pullback σ σ).Opens)
    (p : ∀ k, (B k).toScheme ⟶ (emb ⁻¹ᵁ U K 2).toScheme) (q : ∀ l, (C l).toScheme ⟶ (actionPolarOpen emb b).toScheme)
    (c : ∀ k, BaseCorrection (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) σ (B k)) (e : ∀ l, BaseCorrection (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) σ (C l))
    (o : Spec (.of K) ⟶ (actionPolarOpen emb b).toScheme) :=
    let Y := Over.mk (π ≫ σ)
    let data := PolarData emb b u rep π he d hd i j B C p q c e o
    (∀ (proj : Y ⟶ curve.variety) (u : 𝟙_ (Over (Spec (.of K))) ⟶ Y) (v : Y ⟶ Y) (w : Y ⊗ Y ⟶ Y), data proj u v w →
      ComplexTest (fun t : CP₀ ⟶ (Y ⊗ Y) ⊗ Y =>
        let x := t ≫ fst (Y ⊗ Y) Y ≫ fst Y Y
        let y := t ≫ fst (Y ⊗ Y) Y ≫ snd Y Y
        let z := t ≫ snd (Y ⊗ Y) Y
        plus w (plus w x y) z = plus w x (plus w y z)))

def PolarUnit (he : emb ≫ projection (Fin 3) K = curve.variety.hom)
    (d : Γ((I₀).toScheme,⊤))
    (hd : d * (curve.variety.left.homOfLE (show I₀ ≤ actionPolarOpen emb b from inf_le_right)).appTop (actionPolarParam emb b) = 1)
    (i : 𝔸(Unit; (emb ⁻¹ᵁ U K 2).toScheme) ⟶ X) (j : 𝔸(Unit; (actionPolarOpen emb b).toScheme) ⟶ X)
    {P Q : Type} (B : P → (pullback σ σ).Opens) (C : Q → (pullback σ σ).Opens)
    (p : ∀ k, (B k).toScheme ⟶ (emb ⁻¹ᵁ U K 2).toScheme) (q : ∀ l, (C l).toScheme ⟶ (actionPolarOpen emb b).toScheme)
    (c : ∀ k, BaseCorrection (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) σ (B k)) (e : ∀ l, BaseCorrection (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) σ (C l))
    (o : Spec (.of K) ⟶ (actionPolarOpen emb b).toScheme) :=
    let Y := Over.mk (π ≫ σ)
    let data := PolarData emb b u rep π he d hd i j B C p q c e o
    (∀ (proj : Y ⟶ curve.variety) (u : 𝟙_ (Over (Spec (.of K))) ⟶ Y) (v : Y ⟶ Y) (w : Y ⊗ Y ⟶ Y), data proj u v w →
      ComplexTest (fun t : CP₀ ⟶ Y => plus w (toUnit CP₀ ≫ u) t = t))

def PolarInverse (he : emb ≫ projection (Fin 3) K = curve.variety.hom)
    (d : Γ((I₀).toScheme,⊤))
    (hd : d * (curve.variety.left.homOfLE (show I₀ ≤ actionPolarOpen emb b from inf_le_right)).appTop (actionPolarParam emb b) = 1)
    (i : 𝔸(Unit; (emb ⁻¹ᵁ U K 2).toScheme) ⟶ X) (j : 𝔸(Unit; (actionPolarOpen emb b).toScheme) ⟶ X)
    {P Q : Type} (B : P → (pullback σ σ).Opens) (C : Q → (pullback σ σ).Opens)
    (p : ∀ k, (B k).toScheme ⟶ (emb ⁻¹ᵁ U K 2).toScheme) (q : ∀ l, (C l).toScheme ⟶ (actionPolarOpen emb b).toScheme)
    (c : ∀ k, BaseCorrection (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) σ (B k)) (e : ∀ l, BaseCorrection (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) σ (C l))
    (o : Spec (.of K) ⟶ (actionPolarOpen emb b).toScheme) :=
    let Y := Over.mk (π ≫ σ)
    let data := PolarData emb b u rep π he d hd i j B C p q c e o
    (∀ (proj : Y ⟶ curve.variety) (u : 𝟙_ (Over (Spec (.of K))) ⟶ Y) (v : Y ⟶ Y) (w : Y ⊗ Y ⟶ Y), data proj u v w →
      ComplexTest (fun t : CP₀ ⟶ Y => plus w t (t ≫ v) = toUnit CP₀ ≫ u))

include rep in
theorem installPolarData [IrreducibleSpace curve.variety.left] (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b) (he : emb ≫ projection (Fin 3) K = curve.variety.hom)
    (d : Γ((I₀).toScheme,⊤))
    (hd : d * (curve.variety.left.homOfLE (show I₀ ≤ actionPolarOpen emb b from inf_le_right)).appTop (actionPolarParam emb b) = 1)
    (i : 𝔸(Unit; (emb ⁻¹ᵁ U K 2).toScheme) ⟶ X) (j : 𝔸(Unit; (actionPolarOpen emb b).toScheme) ⟶ X)
    (hi : IsPullback (𝔸(Unit; (emb ⁻¹ᵁ U K 2).toScheme) ↘ (emb ⁻¹ᵁ U K 2).toScheme) i (emb ⁻¹ᵁ U K 2).ι π)
    (hj : IsPullback (𝔸(Unit; (actionPolarOpen emb b).toScheme) ↘ (actionPolarOpen emb b).toScheme) j (actionPolarOpen emb b).ι π)
    (glue : picGeoGlueFirst (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) ≫ i = second (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) d ≫ j)
    {P Q : Type} (B : P → (pullback σ σ).Opens) (C : Q → (pullback σ σ).Opens)
    (sec tan uvu vuu : P) (uuv vvv : Q)
    (indicesU : ∀ k : P, k = sec ∨ k = tan ∨ k = uvu ∨ k = vuu)
    (indicesV : ∀ k : Q, k = uuv ∨ k = vvv)
    (h₁ : ∀ P Q : curve.pointsOver ℂ, P ≠ 0 → Q ≠ 0 → P + Q ≠ 0 →
       (CartesianMonoidalCategory.lift P.toMul Q.toMul).left (⊥ : PrimeSpectrum ℂ) ∈ B sec ⊔ B tan)
    (h₂ : ∀ P : curve.pointsOver ℂ, P ≠ 0 → polarPairIn (A := curve) (B uvu) P 0)
    (h₃ : ∀ Q : curve.pointsOver ℂ, Q ≠ 0 → polarPairIn (A := curve) (B vuu) 0 Q)
    (h₄ : ∀ P Q : curve.pointsOver ℂ, P ≠ 0 → Q ≠ 0 → P + Q = 0 →
      polarPairIn (A := curve) (C uuv) P Q)
    (h₅ : polarPairIn (A := curve) (C vvv) 0 0)
    (p : ∀ k, (B k).toScheme ⟶ (emb ⁻¹ᵁ U K 2).toScheme) (q : ∀ l, (C l).toScheme ⟶ (actionPolarOpen emb b).toScheme)
    (hp : ∀ k, p k ≫ (emb ⁻¹ᵁ U K 2).ι = (B k).ι ≫ μ₀)
    (hq : ∀ l, q l ≫ (actionPolarOpen emb b).ι = (C l).ι ≫ μ₀)
    (c : ∀ k, BaseCorrection (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) σ (B k)) (e : ∀ l, BaseCorrection (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) σ (C l))
    (law_sec : OnPatch (actionPolarParam emb b) μ₀ (actualUUUTest (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ)) (actualUUUSlope (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ) u) (c sec) (.inl (p sec)))
    (law_tan : OnPatch (actionPolarParam emb b) μ₀ (actualUUUTest (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ)) (actualUUUSlope (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ) u) (c tan) (.inl (p tan)))
    (law_uvu : OnPatch (actionPolarParam emb b) μ₀ (actualUUUTest (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ)) (actualUUUSlope (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ) u) (c uvu) (.inl (p uvu)))
    (law_vuu : OnPatch (actionPolarParam emb b) μ₀ (actualUUUTest (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ)) (actualUUUSlope (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ) u) (c vuu) (.inl (p vuu)))
    (law_uuv : OnPatch (actionPolarParam emb b) μ₀ (actualUUUTest (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ)) (actualUUUSlope (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ) u) (e uuv) (.inr (q uuv)))
    (law_vvv : OnPatch (actionPolarParam emb b) μ₀ (actualUUUTest (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ)) (actualUUUSlope (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ) u) (e vvv) (.inr (q vvv)))
    (hcover : (emb ⁻¹ᵁ U K 2) ⊔ (actionPolarOpen emb b) = ⊤) 
    (o : Spec (.of K) ⟶ (actionPolarOpen emb b).toScheme) (ho : o ≫ (actionPolarOpen emb b).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ curve.variety).left)
    (pair : PolarComm emb b u rep π he d hd i j B C p q c e o ∧ PolarAssocTest emb b u rep π he d hd i j B C p q c e o)
    (unit : PolarUnit emb b u rep π he d hd i j B C p q c e o)
    (inverse : PolarInverse emb b u rep π he d hd i j B C p q c e o) :
    let Y := Over.mk (π ≫ σ)
    let data := PolarData emb b u rep π he d hd i j B C p q c e o
    ∃ (proj : Y ⟶ curve.variety) (u : 𝟙_ (Over (Spec (.of K))) ⟶ Y) (v : Y ⟶ Y) (w : Y ⊗ Y ⟶ Y), data proj u v w ∧
      ∃ (_ : GrpObj Y) (_ : IsCommMonObj Y), IsMonHom proj ∧
        (∀ (T : Over (Spec (.of K))) (x y : T ⟶ Y), x * y = plus w x y) ∧
        (∀ (T : Over (Spec (.of K))) (x : T ⟶ Y), x⁻¹ = x ≫ v) ∧
        (∀ (T : Over (Spec (.of K))), (1 : T ⟶ Y) = toUnit T ≫ u) := by
  exact installPolarCharts emb b u rep π hb he d hd i j hi hj glue B C sec tan uvu vuu uuv vvv
    indicesU indicesV h₁ h₂ h₃ h₄ h₅ p q hp hq c e law_sec law_tan law_uvu law_vuu law_uuv law_vvv
    hcover o ho pair.1 pair.2 unit inverse
#print axioms installPolarData
end
end Q484.HeightFull.ActualVectorAtlas
