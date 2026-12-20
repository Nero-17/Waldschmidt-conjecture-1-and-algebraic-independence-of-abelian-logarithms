import Q484.HeightFull.ActualUUVBase
import Q484.HeightFull.ActualAffineCoordinatePivot
import Q484.HeightFull.ActualPolarLawOverlap

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.AddGraph Q484.Main ActualVectorAtlas
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem actualUUVBaseZero {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (a b : K)
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b))
    (L : (pullback C.variety.hom C.variety.hom).Opens)
    (f g : L.toScheme ⟶ (e ⁻¹ᵁ U K 2).toScheme)
    (h : L.toScheme ⟶ (actionPolarOpen e b).toScheme)
    (hf : f ≫ (e ⁻¹ᵁ U K 2).ι = L.ι ≫ pullback.fst C.variety.hom C.variety.hom)
    (hg : g ≫ (e ⁻¹ᵁ U K 2).ι = L.ι ≫ pullback.snd C.variety.hom C.variety.hom) :
    let s := h.appTop (actionPolarParam e b)
    let w := h.appTop ((vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2))
    let x := f.appTop (actualAffinePivotRatio e 0)
    let y := f.appTop (actualAffinePivotRatio e 1)
    ∃ D : Γ(L.toScheme,⊤), (∀ φ : Γ(L.toScheme,⊤) →+* ℂ, φ s = 0 → φ D = 1) ∧
      ∃ (B : (pullback C.variety.hom C.variety.hom).Opens) (p : B.toScheme ⟶ L.toScheme)
        (c : Correction (e ⁻¹ᵁ U K 2) (actionPolarOpen e b) (𝟙 C.variety.left) (pullback.fst C.variety.hom C.variety.hom) (pullback.snd C.variety.hom C.variety.hom) B),
        p ≫ L.ι = B.ι ∧ (∀ t : L.toScheme, t ∈ L.toScheme.basicOpen D → L.ι t ∈ B) ∧
        c.first = .inl (p ≫ f) ∧ c.secondInput = .inl (p ≫ g) ∧
        (∀ {T : Scheme.{0}} (r : T ⟶ B.toScheme), (r ≫ p).appTop s = 0 → r.appTop c.value = 0) ∧
        ∀ {T : Scheme.{0}} (r : T ⟶ B.toScheme) (φ : Γ(T,⊤) →+* ℂ) (m i j k : ℂ),
          let ψ := φ.comp (r ≫ p).appTop.hom
          m * (ψ s - ψ x * ψ w) = 1 - ψ y * ψ w → ψ s * k = 1 →
          φ (r.appTop c.value) = -m + polarShift
            (Sum.inr (r ≫ p ≫ h) : Input (e ⁻¹ᵁ U K 2) (actionPolarOpen e b) T) k -
            polarShift (restrictInput _ _ r c.first) i -
            polarShift (restrictInput _ _ r c.secondInput) j := by
  intro s w x y
  obtain ⟨d,hw,t,hd⟩ := actualPolarLawChart e a b he image
  let D := 1 - x * s * h.appTop d
  obtain ⟨B,p,hp,cover,hu⟩ := actualUUVBasic L D
  obtain ⟨q,hq⟩ := hu.exists_right_inv
  let z := p.appTop (y * s * h.appTop d - x * h.appTop d) * q
  let c : Correction (e ⁻¹ᵁ U K 2) (actionPolarOpen e b) (𝟙 C.variety.left) (pullback.fst C.variety.hom C.variety.hom) (pullback.snd C.variety.hom C.variety.hom) B :=
    { first := .inl (p ≫ f)
      secondInput := .inl (p ≫ g)
      first_eq := by simp only [foot,Category.assoc,hf,Category.comp_id,← hp]
      second_eq := by simp only [foot,Category.assoc,hg,Category.comp_id,← hp]
      value := z }
  refine ⟨D,?_,B,p,c,hp,cover,rfl,rfl,?_,?_⟩
  · intro φ hs
    simp [D,hs]
  · intro T r hs
    have hd' : h.appTop d = s * h.appTop t := by rw [hd,map_mul]; rfl
    rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply] at hs
    simp only [c,z,hd',map_mul,map_sub,hs,zero_mul,mul_zero,sub_zero]
  intro T r φ m i j k ψ hm hk
  simp only [c,restrictInput,polarShift,sub_zero]
  dsimp only [ψ,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,RingHom.comp_apply] at hm hk
  have eq : w = s ^ 2 * h.appTop d := by
    dsimp only [w,s]
    rw [hw,map_mul,map_pow]
  have hw' := congrArg φ (congrArg r.appTop (congrArg p.appTop eq))
  have hq' := congrArg φ (congrArg r.appTop hq)
  simp only [D,z,map_mul,map_pow,map_sub,map_one] at hw' hq' ⊢
  exact actualUUVValue _ _ _ _ _ _ m k hw' hq' hm hk

#print axioms actualUUVBaseZero
end Q484.HeightFull
