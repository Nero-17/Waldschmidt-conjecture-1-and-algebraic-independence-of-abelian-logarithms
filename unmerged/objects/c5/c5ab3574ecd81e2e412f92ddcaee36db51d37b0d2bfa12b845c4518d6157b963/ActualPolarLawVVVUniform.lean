import Q484.HeightFull.ActualPolarLawVVVBaseOrigin
namespace Q484.HeightFull
set_option quotPrecheck false
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open CategoryTheory.Limits
open ActualVectorAtlas
open Q484.Crystal
open CartesianMonoidalCategory
variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
local notation "σ" => C.variety.hom
local notation "F₁" => pullback.fst σ σ
local notation "F₂" => pullback.snd σ σ
local notation "N₀" => ((fst C.variety C.variety * snd C.variety C.variety)⁻¹).left
local notation "V" => actionPolarOpen e b
local notation "Ω" => ((F₁ ⁻¹ᵁ (V) ⊓ F₂ ⁻¹ᵁ (V) ⊓ N₀ ⁻¹ᵁ (V)) : (pullback σ σ).Opens)

theorem actualPolarLawVVVUniform
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : C.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    [IrreducibleSpace C.variety.left] (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b)
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (a₄ : K) (ha₄ : (markedShort g₂ g₃).a₄ = algebraMap K ℂ a₄)
    (image : Set.range e = ↑(vectorCubicSet a₄ b))
    {P : Scheme.{0}} (o : P ⟶ (V).toScheme) (z : P ⟶ pullback σ σ)
    (h₁ : z ≫ F₁ = o ≫ (V).ι) (h₂ : z ≫ F₂ = o ≫ (V).ι)
    (h₃ : z ≫ N₀ = o ≫ (V).ι)
    (hs : o.appTop (actionPolarParam e b) = 0)
    (hw : o.appTop ((vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2)) = 0) :
    let S := actionPolarParam e b
    let D := (vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2)
    ∃ M : (Ω).toScheme.Opens,
    (∃ x : P ⟶ M.toScheme, x ≫ M.ι ≫ (Ω).ι = z) ∧
    ∀ (T : Over (Spec (.of K))) [LocallyOfFiniteType T.hom] [IsIntegral T.left]
    (f g h : T ⟶ vectorOpen C (actionPolarOpen e b))
    (j : T ⟶ C.variety ⨯ C.variety) [IsOpenImmersion j.left]
    (hf : j ≫ prod.fst = f ≫ vectorOpenMap C _)
    (hg : j ≫ prod.snd = g ≫ vectorOpenMap C _)
    (origin : ∃ p : Over.mk (fieldSpecMap K ℂ) ⟶ T, p ≫ j = prod.lift (1 : Over.mk (fieldSpecMap K ℂ) ⟶ C.variety) (1 : Over.mk (fieldSpecMap K ℂ) ⟶ C.variety))
    (sum : (h ≫ vectorOpenMap C _) * ((f ≫ vectorOpenMap C _) * (g ≫ vectorOpenMap C _)) = 1) 
    (L : (pullback C.variety.hom C.variety.hom).Opens)
    (a : L.toScheme ⟶ T.left)
    (m : T ⟶ Over.mk ((Ω).ι ≫ F₁ ≫ σ))
    (left : f.left ≫ (V).ι = (m.left ≫ (Ω).ι) ≫ F₁)
    (right : g.left ≫ (V).ι = (m.left ≫ (Ω).ι) ≫ F₂)
    (ha : a ≫ m.left ≫ (Ω).ι = L.ι)
    (q : T.left ⟶ M.toScheme), q ≫ M.ι = m.left →
    let s := f.left.appTop S
    let w := f.left.appTop D
    ∃ pos : L.toScheme ⟶ (actionPolarOpen e b).toScheme,
    pos ≫ (actionPolarOpen e b).ι = a ≫ ((f ≫ vectorOpenMap C _) * (g ≫ vectorOpenMap C _)).left ∧
    ∃ (l c : Γ(T.left,⊤)) (patch : Correction (e ⁻¹ᵁ U K 2) (actionPolarOpen e b) (𝟙 C.variety.left) (pullback.fst C.variety.hom C.variety.hom) (pullback.snd C.variety.hom C.variety.hom) L),
      patch.first = .inr (a ≫ f.left) ∧ patch.secondInput = .inr (a ≫ g.left) ∧
      w = l*s+c ∧ (∃ y, patch.value = a.appTop c*y) ∧
      pos ≫ (actionPolarOpen e b).ι = L.ι ≫ (fst C.variety C.variety * snd C.variety C.variety).left ∧
      (∀ (hz : (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1),
        pivotRatios e 1 (0 : C.pointsOver ℂ) hz = ![0,1,0] →
        ∀ o : Spec (.of K) ⟶ (actionPolarOpen e b).toScheme,
        o ≫ (actionPolarOpen e b).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ C.variety).left →
        ∀ z : Spec (.of K) ⟶ L.toScheme, z ≫ a ≫ f.left = o → z.appTop patch.value = 0) ∧
      let O := (e ⁻¹ᵁ U K 2) ⊓ actionPolarOpen e b
      OnPatch S (fst C.variety C.variety * snd C.variety C.variety).left
        (actualUUUTest (A:=C) O (pullback.fst C.variety.hom C.variety.hom) (pullback.snd C.variety.hom C.variety.hom))
        (actualUUUSlope (A:=C) O (pullback.fst C.variety.hom C.variety.hom) (pullback.snd C.variety.hom C.variety.hom) u) patch (.inr pos) := by
  intro S D
  obtain ⟨F,G,H,A₀,B₀,hF,hG,hH,coeff⟩ := actualPolarLawVVVBase e b a₄
  obtain ⟨p,hp,pF,pG,_⟩ := actualPolarLawVVVBaseOrigin e b o z h₁ h₂ h₃ F G H hF hG hH
  have van (r : (Ω).toScheme ⟶ (V).toScheme) (hr : p ≫ r = o)
      (v : Γ((V).toScheme,⊤)) (hv : o.appTop v = 0) : p.appTop (r.appTop v) = 0 := by
    change (p ≫ r).appTop v = 0
    rw [hr,hv]
  let s₀ := F.appTop S
  let w₀ := F.appTop D
  let t₀ := G.appTop S
  let v₀ := G.appTop D
  let d₀ := 1-A₀*s₀*(v₀+w₀)-B₀*(v₀^2+v₀*w₀+w₀^2)
  let n₀ := t₀^2+t₀*s₀+s₀^2+A₀*v₀^2
  let R := d₀ * ((d₀^3+A₀*n₀^2*d₀+B₀*n₀^3) * (d₀^2-B₀*(w₀*d₀-n₀*s₀)^2))
  let M := (Ω).toScheme.basicOpen R
  have hR : p.appTop R = 1 := by
    simp only [R,d₀,n₀,s₀,w₀,t₀,v₀,map_mul,map_add,map_sub,map_pow,map_one,
      van F pF S hs,van F pF D hw,van G pG S hs,van G pG D hw]
    ring
  refine ⟨M,?_,?_⟩
  · have hr : Set.range p ⊆ Set.range M.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x,rfl⟩
      change x ∈ p ⁻¹ᵁ ((Ω).toScheme.basicOpen R)
      erw [Scheme.preimage_basicOpen_top p R,hR]
      apply (P.mem_basicOpen 1 x (show x ∈ (⊤ : P.Opens) from Set.mem_univ _)).mpr
      rw [map_one]
      exact isUnit_one
    refine ⟨IsOpenImmersion.lift M.ι p hr,?_⟩
    rw [← Category.assoc,IsOpenImmersion.lift_fac,hp]
  intro T _ _ f g h j _ hf hg origin sum L a m left right ha q hq
  have hcoeff : ∀ i : Over.mk (fieldSpecMap K ℂ) ⟶ T,
      ev i (m.left.appTop A₀) = (markedShort g₂ g₃).a₄ ∧
      ev i (m.left.appTop B₀) = (markedShort g₂ g₃).a₆ := by
    intro i
    rw [ha₄,hb]
    exact coeff m i
  obtain ⟨_,rest⟩ := actualPolarLawVVVCombined e b u rep hb T f g h j hf hg origin sum
    he a₄ ha₄ image L a p A₀ B₀ F G (Ω).ι hF hG m.left left right ha hcoeff
    (van F pF S hs) (van F pF D hw) (van G pG S hs) (van G pG D hw)
  exact rest q hq
#print axioms actualPolarLawVVVUniform
end Q484.HeightFull

