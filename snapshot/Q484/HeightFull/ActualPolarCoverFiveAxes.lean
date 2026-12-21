import Q484.HeightFull.ActualPolarCoverFiveAffine
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical CategoryTheory.Obj
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option quotPrecheck false
open CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory ActualVectorAtlas
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
local notation "σ" => A.variety.hom
local notation "F₀" => (fst A.variety A.variety).left
local notation "G₀" => (snd A.variety A.variety).left
local notation "M₀" => (fst A.variety A.variety * snd A.variety A.variety).left
local notation "Z₀" => Spec (.of ℂ)
local notation "O₀" => (0 : A.pointsOver ℂ).toMul.left

theorem actualPolarCoverFiveAxes {I J : Type}
    (B : I → (pullback σ σ).Opens) (C : J → (pullback σ σ).Opens)
    (uvu vuu : I) (vvv : J)
    (U V : A.variety.left.Opens)
    (mem : ∀ P : A.pointsOver ℂ, P ≠ 0 → P.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U)
    (o : Z₀ ⟶ V.toScheme) (ho : o ≫ V.ι = O₀)
    (s : Γ(V.toScheme,⊤)) (hz : o.appTop s = 0)
    (L R T : (pullback σ σ).Opens)
    (hl : (F₀ ⁻¹ᵁ U) ⊓ (G₀ ⁻¹ᵁ V) ⊓ (M₀ ⁻¹ᵁ U) ≤ L)
    (hr : (F₀ ⁻¹ᵁ V) ⊓ (G₀ ⁻¹ᵁ U) ⊓ (M₀ ⁻¹ᵁ U) ≤ R)
    (ht : (F₀ ⁻¹ᵁ V) ⊓ (G₀ ⁻¹ᵁ V) ⊓ (M₀ ⁻¹ᵁ V) ≤ T)
    (l : L.toScheme ⟶ V.toScheme) (r : R.toScheme ⟶ V.toScheme)
    (el : l ≫ V.ι = L.ι ≫ G₀) (er : r ≫ V.ι = R.ι ≫ F₀)
    (left : ∀ z : Z₀ ⟶ L.toScheme, z.appTop (l.appTop s) = 0 →
       ∃ t : Z₀ ⟶ (B uvu).toScheme, t ≫ (B uvu).ι = z ≫ L.ι)
    (right : ∀ z : Z₀ ⟶ R.toScheme, z.appTop (r.appTop s) = 0 →
       ∃ t : Z₀ ⟶ (B vuu).toScheme, t ≫ (B vuu).ι = z ≫ R.ι)
    (f g : T.toScheme ⟶ V.toScheme)
    (ef : f ≫ V.ι = T.ι ≫ F₀) (eg : g ≫ V.ι = T.ι ≫ G₀)
    (W : Γ(V.toScheme,⊤)) (hw : o.appTop W = 0)
    (a b : Γ(T.toScheme,⊤))
    (basic : let x := f.appTop s
             let y := f.appTop W
             let u := g.appTop s
             let v := g.appTop W
             let d := 1-a*x*(v+y)-b*(v^2+v*y+y^2)
             let n := u^2+u*x+x^2+a*v^2
             let H := d * ((d^3+a*n^2*d+b*n^3) * (d^2-b*(y*d-n*x)^2))
             ∀ t : T.toScheme, t ∈ T.toScheme.basicOpen H → T.ι t ∈ C vvv) :
    (∀ P : A.pointsOver ℂ, P ≠ 0 → polarPairIn (A := A) (B uvu) P 0) ∧
    (∀ Q : A.pointsOver ℂ, Q ≠ 0 → polarPairIn (A := A) (B vuu) 0 Q) ∧
    polarPairIn (A := A) (C vvv) 0 0 := by
  have h₀ : O₀ (⊥ : PrimeSpectrum ℂ) ∈ V := by
    rw [← ho]
    exact (o (⊥ : PrimeSpectrum ℂ)).property
  refine ⟨?_,?_,?_⟩
  · intro P hp
    refine polarPairAxisOrigin (A := A) o ho s hz l left
      (polarPairTriple (A := A) hl P 0 (mem P hp) h₀ (by rw [add_zero]; exact mem P hp)) ?_
    intro w he
    rw [el,← Category.assoc,he]
    exact congrArg CommaMorphism.left (lift_snd P.toMul (0 : A.pointsOver ℂ).toMul)
  · intro Q hq
    refine polarPairAxisOrigin (A := A) o ho s hz r right
      (polarPairTriple (A := A) hr 0 Q h₀ (mem Q hq) (by rw [zero_add]; exact mem Q hq)) ?_
    intro w he
    rw [er,← Category.assoc,he]
    exact congrArg CommaMorphism.left (lift_fst (0 : A.pointsOver ℂ).toMul Q.toMul)
  · obtain ⟨p,hp⟩ := polarPairTriple (A := A) ht 0 0 h₀ h₀ (by rw [add_zero]; exact h₀)
    have e₁ : p ≫ f = o := by
      apply (cancel_mono V.ι).mp
      rw [Category.assoc,ef,← Category.assoc,hp,ho]
      exact congrArg CommaMorphism.left (lift_fst (0 : A.pointsOver ℂ).toMul (0 : A.pointsOver ℂ).toMul)
    have e₂ : p ≫ g = o := by
      apply (cancel_mono V.ι).mp
      rw [Category.assoc,eg,← Category.assoc,hp,ho]
      exact congrArg CommaMorphism.left (lift_snd (0 : A.pointsOver ℂ).toMul (0 : A.pointsOver ℂ).toMul)
    obtain ⟨⟨q,hq⟩,_⟩ := actualPolarLawNeighborhood p a b (f.appTop s) (f.appTop W)
      (g.appTop s) (g.appTop W)
      (by change (p ≫ f).appTop s = 0; rwa [e₁])
      (by change (p ≫ f).appTop W = 0; rwa [e₁])
      (by change (p ≫ g).appTop s = 0; rwa [e₂])
      (by change (p ≫ g).appTop W = 0; rwa [e₂])
    apply polarPairInOfMem
    rw [← hp,← hq]
    exact basic _ (q (⊥ : PrimeSpectrum ℂ)).property

#print axioms actualPolarCoverFiveAxes
end Q484.HeightFull
