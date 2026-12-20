import Q484.HeightFull.ActualPolarLawVVVUniform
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

theorem actualPolarLawVVVApplied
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
    let T : Over (Spec (.of K)) := Over.mk (M.ι ≫ (Ω).ι ≫ F₁ ≫ σ)
    ∃ f g : T ⟶ vectorOpen C (V),
    f.left ≫ (V).ι = (M.ι ≫ (Ω).ι) ≫ F₁ ∧
    g.left ≫ (V).ι = (M.ι ≫ (Ω).ι) ≫ F₂ ∧
    ∀ [LocallyOfFiniteType T.hom] [IsIntegral T.left]
      (h : T ⟶ vectorOpen C (V))
      (p : Over.mk (fieldSpecMap K ℂ) ⟶ T)
      (p₁ : p ≫ f ≫ vectorOpenMap C _ = 1)
      (p₂ : p ≫ g ≫ vectorOpenMap C _ = 1)
      (sum : (h ≫ vectorOpenMap C _) * ((f ≫ vectorOpenMap C _) * (g ≫ vectorOpenMap C _)) = 1)
      (L : (pullback σ σ).Opens) (a : L.toScheme ⟶ T.left)
      (ha : a ≫ M.ι ≫ (Ω).ι = L.ι),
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
  obtain ⟨M,hx,run⟩ := actualPolarLawVVVUniform e b u rep hb he a₄ ha₄ image o z h₁ h₂ h₃ hs hw
  refine ⟨M,hx,?_⟩
  intro T
  obtain ⟨F,G,_,_,_,hF,hG,_,_⟩ := actualPolarLawVVVBase e b a₄
  let k := M.ι ≫ (Ω).ι
  let m : T ⟶ Over.mk ((Ω).ι ≫ F₁ ≫ σ) := Over.homMk M.ι rfl
  have left : (M.ι ≫ F) ≫ (V).ι = k ≫ F₁ := by
    rw [Category.assoc,hF,← Category.assoc]
  have right : (M.ι ≫ G) ≫ (V).ι = k ≫ F₂ := by
    rw [Category.assoc,hG,← Category.assoc]
  let f : T ⟶ vectorOpen C (V) := Over.homMk (M.ι ≫ F) (by
    change (M.ι ≫ F) ≫ (V).ι ≫ σ = M.ι ≫ (Ω).ι ≫ F₁ ≫ σ
    rw [← Category.assoc,left]
    simp only [k,Category.assoc])
  let g : T ⟶ vectorOpen C (V) := Over.homMk (M.ι ≫ G) (by
    change (M.ι ≫ G) ≫ (V).ι ≫ σ = M.ι ≫ (Ω).ι ≫ F₁ ≫ σ
    rw [← Category.assoc,right,Category.assoc,← pullback.condition]
    simp only [k,Category.assoc])
  refine ⟨f,g,left,right,?_⟩
  intro _ _ h p p₁ p₂ sum L a ha
  let j := prod.lift (f ≫ vectorOpenMap C _) (g ≫ vectorOpenMap C _)
  let r := prod.lift (fst C.variety C.variety) (snd C.variety C.variety)
  let t := CartesianMonoidalCategory.lift
    (prod.fst : C.variety ⨯ C.variety ⟶ C.variety) prod.snd
  haveI : IsIso r := by
    refine ⟨t,?_,?_⟩
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [r,t,Category.assoc,CartesianMonoidalCategory.lift_fst,prod.lift_fst,Category.id_comp]
      · simp only [r,t,Category.assoc,CartesianMonoidalCategory.lift_snd,prod.lift_snd,Category.id_comp]
    · apply prod.hom_ext
      · simp only [r,t,Category.assoc,CartesianMonoidalCategory.lift_fst,prod.lift_fst,Category.id_comp]
      · simp only [r,t,Category.assoc,CartesianMonoidalCategory.lift_snd,prod.lift_snd,Category.id_comp]
  let j₀ := CartesianMonoidalCategory.lift (f ≫ vectorOpenMap C _) (g ≫ vectorOpenMap C _)
  have hj₀ : j₀.left = k := by
    apply pullback.hom_ext
    · exact (congrArg (fun v : T ⟶ C.variety => v.left) (CartesianMonoidalCategory.lift_fst _ _)).trans left
    · exact (congrArg (fun v : T ⟶ C.variety => v.left) (CartesianMonoidalCategory.lift_snd _ _)).trans right
  have hj : j = j₀ ≫ r := by
    apply prod.hom_ext
    · simp only [j,j₀,r,Category.assoc,prod.lift_fst,CartesianMonoidalCategory.lift_fst]
    · simp only [j,j₀,r,Category.assoc,prod.lift_snd,CartesianMonoidalCategory.lift_snd]
  haveI : IsOpenImmersion j.left := by
    rw [hj]
    change IsOpenImmersion (j₀.left ≫ r.left)
    rw [hj₀]
    dsimp only [k]
    infer_instance
  have origin : p ≫ j = prod.lift (1 : Over.mk (fieldSpecMap K ℂ) ⟶ C.variety)
      (1 : Over.mk (fieldSpecMap K ℂ) ⟶ C.variety) := by
    apply prod.hom_ext
    · simpa only [j,Category.assoc,prod.lift_fst] using p₁
    · simpa only [j,Category.assoc,prod.lift_snd] using p₂
  exact run T f g h j (prod.lift_fst _ _) (prod.lift_snd _ _) ⟨p,origin⟩ sum L a m
    left right ha (𝟙 M.toScheme) (Category.id_comp _)

#print axioms actualPolarLawVVVApplied
end Q484.HeightFull
