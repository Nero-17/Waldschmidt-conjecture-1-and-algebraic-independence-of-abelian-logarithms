import Q484.HeightFull.ActualPolarCoverFiveTriple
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

theorem actualPolarCoverFiveAffine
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
    (ht : ∀ w : Z₀ ⟶ L.toScheme,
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
    (h₂ : ∀ P : A.pointsOver ℂ, P ≠ 0 → polarPairIn (A := A) (B uvu) P 0)
    (h₃ : ∀ Q : A.pointsOver ℂ, Q ≠ 0 → polarPairIn (A := A) (B vuu) 0 Q)
    (h₅ : polarPairIn (A := A) (C vvv) 0 0) :
    iSup (Sum.elim B C) = ⊤ := by
  refine actualPolarCoverFiveJoin (A := A) B C sec tan uvu vuu uuv vvv ?_ h₂ h₃ ?_ h₅
  · intro P Q hp hq hsum
    obtain ⟨w,hw⟩ := polarPairTriple (A := A) hl P Q (mem P hp) (mem Q hq) (mem _ hsum)
    exact actualUUUPairCover e u rep f g hf hg hs ht P Q hsum w hw
  · intro P Q hp hq hsum
    apply polarPairInOfMem
    apply inverseUUVAll (A := A.variety) (e ⁻¹ᵁ U K 2) V N (C uuv) hn h hh o ho s hz D unit basic
    · rw [lift_fst]
      exact mem P hp
    · rw [lift_snd]
      exact mem Q hq
    · rw [lift_fst,lift_snd]
      exact congrArg Additive.toMul hsum

#print axioms actualPolarCoverFiveAffine
end Q484.HeightFull
