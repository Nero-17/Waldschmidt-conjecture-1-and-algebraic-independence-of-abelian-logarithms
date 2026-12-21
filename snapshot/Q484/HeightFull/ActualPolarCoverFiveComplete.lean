import Q484.HeightFull.ActualPolarCoverFiveAxes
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

theorem actualPolarCoverFiveComplete
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : A.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    {I J : Type} (B : I → (pullback σ σ).Opens) (C : J → (pullback σ σ).Opens)
    (sec tan uvu vuu : I) (uuv vvv : J)
    (mem : ∀ P : A.pointsOver ℂ, P ≠ 0 → P.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (L : (pullback σ σ).Opens)
    (hl : (F₀ ⁻¹ᵁ (e ⁻¹ᵁ U K 2)) ⊓ (G₀ ⁻¹ᵁ (e ⁻¹ᵁ U K 2)) ⊓ (M₀ ⁻¹ᵁ (e ⁻¹ᵁ U K 2)) ≤ L)
    (f g : L.toScheme ⟶ (e ⁻¹ᵁ U K 2).toScheme)
    (hf : f ≫ (e ⁻¹ᵁ U K 2).ι = L.ι ≫ pullback.fst σ σ)
    (hg : g ≫ (e ⁻¹ᵁ U K 2).ι = L.ι ≫ pullback.snd σ σ)
    (hs : ∀ w : Z₀ ⟶ L.toScheme,
        picGeoComplexRing ((w ≫ f).appTop (actualAffinePivotRatio e 0)) ≠
          picGeoComplexRing ((w ≫ g).appTop (actualAffinePivotRatio e 0)) →
        ∃ t : Z₀ ⟶ (B sec).toScheme, t ≫ (B sec).ι = w ≫ L.ι)
    (ht₀ : ∀ w : Z₀ ⟶ L.toScheme,
        picGeoComplexRing ((w ≫ g).appTop (actualAffinePivotRatio e 1)) +
          picGeoComplexRing ((w ≫ f).appTop (actualAffinePivotRatio e 1)) ≠ 0 →
        ∃ t : Z₀ ⟶ (B tan).toScheme, t ≫ (B tan).ι = w ≫ L.ι)
    (V : A.variety.left.Opens) (N : (pullback σ σ).Opens)
    (hn : (F₀ ⁻¹ᵁ (e ⁻¹ᵁ U K 2)) ⊓ (G₀ ⁻¹ᵁ (e ⁻¹ᵁ U K 2)) ⊓ (M₀ ⁻¹ᵁ V) ≤ N)
    (h : N.toScheme ⟶ V.toScheme) (hh : h ≫ V.ι = N.ι ≫ M₀)
    (o : Z₀ ⟶ V.toScheme) (ho : o ≫ V.ι = O₀)
    (s : Γ(V.toScheme,⊤)) (hz : o.appTop s = 0)
    (D : Γ(N.toScheme,⊤)) (unit : ∀ φ : Γ(N.toScheme,⊤) →+* ℂ, φ (h.appTop s) = 0 → φ D = 1)
    (basic : ∀ t : N.toScheme, t ∈ N.toScheme.basicOpen D → N.ι t ∈ C uuv)
    (L₀ R T : (pullback σ σ).Opens)
    (hl₀ : (F₀ ⁻¹ᵁ (e ⁻¹ᵁ U K 2)) ⊓ (G₀ ⁻¹ᵁ V) ⊓ (M₀ ⁻¹ᵁ (e ⁻¹ᵁ U K 2)) ≤ L₀)
    (hr : (F₀ ⁻¹ᵁ V) ⊓ (G₀ ⁻¹ᵁ (e ⁻¹ᵁ U K 2)) ⊓ (M₀ ⁻¹ᵁ (e ⁻¹ᵁ U K 2)) ≤ R)
    (ht : (F₀ ⁻¹ᵁ V) ⊓ (G₀ ⁻¹ᵁ V) ⊓ (M₀ ⁻¹ᵁ V) ≤ T)
    (l : L₀.toScheme ⟶ V.toScheme) (r : R.toScheme ⟶ V.toScheme)
    (el : l ≫ V.ι = L₀.ι ≫ G₀) (er : r ≫ V.ι = R.ι ≫ F₀)
    (left : ∀ z : Z₀ ⟶ L₀.toScheme, z.appTop (l.appTop s) = 0 →
       ∃ t : Z₀ ⟶ (B uvu).toScheme, t ≫ (B uvu).ι = z ≫ L₀.ι)
    (right : ∀ z : Z₀ ⟶ R.toScheme, z.appTop (r.appTop s) = 0 →
       ∃ t : Z₀ ⟶ (B vuu).toScheme, t ≫ (B vuu).ι = z ≫ R.ι)
    (f₀ g₀ : T.toScheme ⟶ V.toScheme)
    (ef : f₀ ≫ V.ι = T.ι ≫ F₀) (eg : g₀ ≫ V.ι = T.ι ≫ G₀)
    (W : Γ(V.toScheme,⊤)) (hw : o.appTop W = 0)
    (a b : Γ(T.toScheme,⊤))
    (basic₀ : let x := f₀.appTop s
             let y := f₀.appTop W
             let u := g₀.appTop s
             let v := g₀.appTop W
             let d := 1-a*x*(v+y)-b*(v^2+v*y+y^2)
             let n := u^2+u*x+x^2+a*v^2
             let H := d * ((d^3+a*n^2*d+b*n^3) * (d^2-b*(y*d-n*x)^2))
             ∀ t : T.toScheme, t ∈ T.toScheme.basicOpen H → T.ι t ∈ C vvv) :
    iSup (Sum.elim B C) = ⊤ := by
  obtain ⟨h₂,h₃,h₅⟩ := actualPolarCoverFiveAxes (A := A) B C uvu vuu vvv
    (e ⁻¹ᵁ U K 2) V mem o ho s hz L₀ R T hl₀ hr ht l r el er left right f₀ g₀ ef eg W hw a b basic₀
  exact actualPolarCoverFiveAffine e u rep B C sec tan uvu vuu uuv vvv mem L hl f g hf hg
    hs ht₀ V N hn h hh o ho s hz D unit basic h₂ h₃ h₅

#print axioms actualPolarCoverFiveComplete
end Q484.HeightFull
