import Q484.HeightFull.ActualUUUChartCoord
import Q484.HeightFull.ActualUUUOriginTests
import Q484.HeightFull.ActualUUURead
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace MonoidalCategory
open Q484.Geometry ActualVectorAtlas Q484.Height Q484.HeightGrid
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 180000
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : Scheme.{0}} (π : E ⟶ A.variety.left)
local notation "σ" => A.variety.hom
local notation "X₀" => (Over.mk (π ≫ σ))
local notation "T" => (Over.mk (fieldSpecMap K ℂ))
open Q484.AddSection Q484.Height.MarkedProjection Q484.AddChange Q484.Projection.ProjectiveChart Q484.Main Q484.Curve Q484.AddGraph Q484.Local
variable (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic]
    (u : A.pointsOver ℂ ≃+ W.Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (k : Fin 3) (hk : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) k),
        ∀ j, P.val j = P.val k * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) k hk j)
local notation "O₀" => (e ⁻¹ᵁ U K 2)
variable {uniform : ℂ →+ A.pointsOver ℂ}
variable {V : A.variety.left.Opens}
  {i : 𝔸(Unit; (O₀).toScheme) ⟶ E} {j : 𝔸(Unit; V.toScheme) ⟶ E}
open CartesianMonoidalCategory
local notation "μ₀" => (fst A.variety A.variety * snd A.variety A.variety).left
local notation "L₀" => (((pullback.fst σ σ) ⁻¹ᵁ (O₀) ⊓ (pullback.snd σ σ) ⁻¹ᵁ (O₀) ⊓ μ₀ ⁻¹ᵁ (O₀)) : (pullback σ σ).Opens)

include rep in
theorem actualUUUChartTests [Smooth π] [Smooth (π ≫ σ)]
    (hi : IsPullback (𝔸(Unit; (O₀).toScheme) ↘ (O₀).toScheme) i (O₀).ι π)
    {S D P Y ζ : ℂ → ℂ} (disc : SlopeDisc S D P Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (onto : Function.Surjective uniform) (kernel : ∀ u, S u = 0 ↔ uniform u = 0)
    (hd : Dense (O₀ : Set A.variety.left))
    (aff : ∀ z, S z ≠ 0 → ∃ h, u (uniform z) = .some (P z) (Y z/2) h) :
    ∃ (f g r : (L₀).toScheme ⟶ (O₀).toScheme),
      f ≫ (O₀).ι = (L₀).ι ≫ pullback.fst σ σ ∧
      g ≫ (O₀).ι = (L₀).ι ≫ pullback.snd σ σ ∧
      r ≫ (O₀).ι = (L₀).ι ≫ μ₀ ∧
    ∃ (B : (pullback σ σ).Opens) (p : B.toScheme ⟶ (L₀).toScheme)
      (c : BaseCorrection (O₀) V σ B),
      p ≫ (L₀).ι = B.ι ∧ c.first = .inl (p ≫ f) ∧ c.secondInput = .inl (p ≫ g) ∧
      c.value * ((p ≫ g).appTop (actualAffinePivotRatio e 0)-(p ≫ f).appTop (actualAffinePivotRatio e 0)) =
        (p ≫ f).appTop (actualAffinePivotRatio e 1)-(p ≫ g).appTop (actualAffinePivotRatio e 1) ∧
      ((p ≫ r) ≫ (O₀).ι = B.ι ≫ (fst A.variety A.variety * snd A.variety A.variety).left) ∧
      (∀ u v : ℂ, S u ≠ 0 → S v ≠ 0 → S (u+v) ≠ 0 → P u ≠ P v →
        ∃ w : Spec (.of ℂ) ⟶ B.toScheme,
          w ≫ B.ι = (lift (uniform u).toMul (uniform v).toMul).left) ∧
      ∀ (m : X₀ ⊗ X₀ ⟶ X₀)
    (law : ∃ z, Computes i j (pullCorrection π σ (L := (pairBase π σ) ⁻¹ᵁ B) c
        (IsOpenImmersion.lift B.ι (((pairBase π σ) ⁻¹ᵁ B).ι ≫ pairBase π σ)
          (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property))
          (IsOpenImmersion.lift_fac _ _ _)) z ∧
        ((pairBase π σ) ⁻¹ᵁ B).ι ≫ m.left =
          homOfVector ((IsOpenImmersion.lift B.ι (((pairBase π σ) ⁻¹ᵁ B).ι ≫ pairBase π σ)
          (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property)) ≫ p ≫ r)
          (fun _ : Unit => z) ≫ i),
    ComplexTest (fun p : (Over.mk (fieldSpecMap K ℂ)) ⟶ X₀ ⊗ X₀ =>
      plus m (p ≫ fst X₀ X₀) (p ≫ snd X₀ X₀) = plus m (p ≫ snd X₀ X₀) (p ≫ fst X₀ X₀)) ∧
    ComplexTest (fun p : (Over.mk (fieldSpecMap K ℂ)) ⟶ (X₀ ⊗ X₀) ⊗ X₀ =>
      let x := p ≫ fst (X₀ ⊗ X₀) X₀ ≫ fst X₀ X₀
      let y := p ≫ fst (X₀ ⊗ X₀) X₀ ≫ snd X₀ X₀
      let z := p ≫ snd (X₀ ⊗ X₀) X₀
      plus m (plus m x y) z = plus m x (plus m y z)) := by
  exact actualUUUOriginTests (A:=A) (U:=O₀) (V:=V) (i:=i) (uniform:=uniform) (j:=j) π hi (S:=S) (D:=D) (P:=P) (Y:=Y) (ζ:=ζ) disc simple onto kernel
    (actualUUUChartIff (A:=A) (W:=W) e u rep) hd (actualAffinePivotRatio e 0) (actualAffinePivotRatio e 1)
    (actualUUUChartCoord (A:=A) (W:=W) (uniform:=uniform) e u rep kernel aff)



#print axioms actualUUUChartTests
end Q484.HeightFull


