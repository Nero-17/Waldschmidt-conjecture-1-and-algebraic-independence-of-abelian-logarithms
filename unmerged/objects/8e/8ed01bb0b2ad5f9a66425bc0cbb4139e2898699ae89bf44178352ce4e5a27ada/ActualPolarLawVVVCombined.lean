import Q484.HeightFull.ActualBostKernelVVV
import Q484.HeightFull.ActualPolarLawVVVCubic
import Q484.HeightFull.ActualPolarLawVVVOnPatch
namespace Q484.HeightFull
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
theorem actualPolarLawVVVCombined {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : C.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    [IrreducibleSpace C.variety.left] (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b)
    (T : Over (Spec (.of K))) [LocallyOfFiniteType T.hom] [IsIntegral T.left]
    (f g h : T ⟶ vectorOpen C (actionPolarOpen e b))
    (j : T ⟶ C.variety ⨯ C.variety) [IsOpenImmersion j.left]
    (hf : j ≫ prod.fst = f ≫ vectorOpenMap C _)
    (hg : j ≫ prod.snd = g ≫ vectorOpenMap C _)
    (origin : ∃ p : Over.mk (fieldSpecMap K ℂ) ⟶ T, p ≫ j = prod.lift (1 : Over.mk (fieldSpecMap K ℂ) ⟶ C.variety) (1 : Over.mk (fieldSpecMap K ℂ) ⟶ C.variety))
    (sum : (h ≫ vectorOpenMap C _) * ((f ≫ vectorOpenMap C _) * (g ≫ vectorOpenMap C _)) = 1) 
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (a₄ : K) (ha₄ : (markedShort g₂ g₃).a₄ = algebraMap K ℂ a₄)
    (image : Set.range e = ↑(vectorCubicSet a₄ b))
    (L : (pullback C.variety.hom C.variety.hom).Opens)
    (a : L.toScheme ⟶ T.left)
    {X P : Scheme.{0}} (p : P ⟶ X) (A₀ B₀ : Γ(X,⊤))
    (F G : X ⟶ (actionPolarOpen e b).toScheme)
    (base : X ⟶ pullback C.variety.hom C.variety.hom)
    (hF : F ≫ (actionPolarOpen e b).ι = base ≫ pullback.fst C.variety.hom C.variety.hom)
    (hG : G ≫ (actionPolarOpen e b).ι = base ≫ pullback.snd C.variety.hom C.variety.hom)
    (m : T.left ⟶ X)
    (left : f.left ≫ (actionPolarOpen e b).ι = (m ≫ base) ≫ pullback.fst C.variety.hom C.variety.hom)
    (right : g.left ≫ (actionPolarOpen e b).ι = (m ≫ base) ≫ pullback.snd C.variety.hom C.variety.hom)
    (ha : a ≫ m ≫ base = L.ι)
    (coeff₀ : ∀ i : Over.mk (fieldSpecMap K ℂ) ⟶ T,
      ev i (m.appTop A₀) = (markedShort g₂ g₃).a₄ ∧ ev i (m.appTop B₀) = (markedShort g₂ g₃).a₆) :
    let A := m.appTop A₀
    let B := m.appTop B₀
    let S := actionPolarParam e b
    let D := (vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2)
    let s := f.left.appTop S
    let t := g.left.appTop S
    let r := h.left.appTop S
    let w := f.left.appTop D
    let v := g.left.appTop D
    let W := h.left.appTop D
    let d := 1-A*s*(v+w)-B*(v^2+v*w+w^2)
    let n := t^2+t*s+s^2+A*v^2
    let s₀ := F.appTop S
    let w₀ := F.appTop D
    let t₀ := G.appTop S
    let v₀ := G.appTop D
    p.appTop s₀ = 0 → p.appTop w₀ = 0 → p.appTop t₀ = 0 → p.appTop v₀ = 0 →
    let d₀ := 1-A₀*s₀*(v₀+w₀)-B₀*(v₀^2+v₀*w₀+w₀^2)
    let n₀ := t₀^2+t₀*s₀+s₀^2+A₀*v₀^2
    let H := d₀ * ((d₀^3+A₀*n₀^2*d₀+B₀*n₀^3) * (d₀^2-B₀*(w₀*d₀-n₀*s₀)^2))
    let M := X.basicOpen H
    (∃ x : P ⟶ M.toScheme, x ≫ M.ι = p) ∧
    ∀ (q : T.left ⟶ M.toScheme),
    q ≫ M.ι = m →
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
  intro A B S D s t r w v W d n s₀ w₀ t₀ v₀ hs hw ht hv d₀ n₀ H M
  obtain ⟨hx,rest⟩ := actualPolarLawVVVCubic e b u rep hb T f g h j hf hg origin sum he a₄ ha₄ image
    (e ⁻¹ᵁ U K 2) L a p A₀ B₀ F G base hF hG m left right ha coeff₀ hs hw ht hv
  refine ⟨hx, ?_⟩
  intro q hq
  obtain ⟨pos,hpos,l,c,patch,hp,hg',h₁,h₂,hc,law⟩ := rest q hq
  let j' := CartesianMonoidalCategory.lift (f ≫ vectorOpenMap C _) (g ≫ vectorOpenMap C _)
  have hj : j'.left = m ≫ base := by
    apply pullback.hom_ext
    · exact (congrArg (fun z : T ⟶ C.variety => z.left) (CartesianMonoidalCategory.lift_fst _ _)).trans left
    · exact (congrArg (fun z : T ⟶ C.variety => z.left) (CartesianMonoidalCategory.lift_snd _ _)).trans right
  have hm : j' ≫ (fst C.variety C.variety * snd C.variety C.variety) =
      (f ≫ vectorOpenMap C _) * (g ≫ vectorOpenMap C _) := by
    rw [MonObj.comp_mul]
    simp only [j', CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
  have hr : pos ≫ (actionPolarOpen e b).ι = L.ι ≫ (fst C.variety C.variety * snd C.variety C.variety).left := by
    rw [hpos, ← hm]
    change a ≫ j'.left ≫ _ = _
    rw [hj, ← Category.assoc, ha]
  refine ⟨pos,hpos,l,c,patch,hp,hg',h₁,hc,hr,fun hz pivot o ho => actualBostKernelVVV e a₄ b he image hz pivot o ho a f.left l c patch.value h₁ hc,?_⟩
  apply actualVVVOnPatch e b u rep hb patch (a ≫ f.left) (a ≫ g.left) pos hp hg' hr (a.appTop l) (a.appTop c)
  · have eq := congrArg a.appTop h₁
    rw [map_add,map_mul] at eq
    exact eq
  · have eq := congrArg a.appTop h₂
    rw [map_add,map_mul] at eq
    exact eq
  · intro φ
    exact law φ

#print axioms actualPolarLawVVVCombined
end Q484.HeightFull



