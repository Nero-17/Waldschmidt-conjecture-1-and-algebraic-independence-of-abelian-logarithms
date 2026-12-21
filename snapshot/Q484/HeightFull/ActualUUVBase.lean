import Q484.HeightFull.ActualUUV
import Q484.HeightFull.ActualAffineCoordinatePivot
import Q484.HeightFull.ActualPolarLawOverlap

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.AddGraph Q484.Main ActualVectorAtlas
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem actualUUVBasic {T : Scheme.{0}} (L : T.Opens) (D : Γ(L.toScheme,⊤)) :
    ∃ (B : T.Opens) (p : B.toScheme ⟶ L.toScheme), p ≫ L.ι = B.ι ∧
      (∀ t : L.toScheme, t ∈ L.toScheme.basicOpen D → L.ι t ∈ B) ∧
      IsUnit (p.appTop D) := by
  let O := L.toScheme.basicOpen D
  let j := O.ι ≫ L.ι
  let B := j.opensRange
  have hr : Set.range B.ι ⊆ Set.range j := by
    rw [Scheme.Opens.range_ι]
    exact Set.Subset.rfl
  let q := IsOpenImmersion.lift j B.ι hr
  refine ⟨B,q ≫ O.ι, ?_, ?_, ?_⟩
  · rw [Category.assoc]
    exact IsOpenImmersion.lift_fac j B.ι hr
  · intro t ht
    exact ⟨⟨t,ht⟩,rfl⟩
  have hu : IsUnit (O.ι.appTop D) := by
    apply O.toScheme.toRingedSpace.isUnit_of_isUnit_germ ⊤ (O.ι.appTop D)
    intro u h
    apply (O.toScheme.mem_basicOpen (O.ι.appTop D) u h).mp
    erw [← Scheme.preimage_basicOpen_top O.ι D]
    exact u.property
  rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply]
  exact hu.map q.appTop.hom

theorem actualUUVBase {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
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
        ∀ {T : Scheme.{0}} (r : T ⟶ B.toScheme) (φ : Γ(T,⊤) →+* ℂ) (m i j k : ℂ),
          let ψ := φ.comp (r ≫ p).appTop.hom
          m * (ψ s - ψ x * ψ w) = 1 - ψ y * ψ w → ψ s * k = 1 →
          φ (r.appTop c.value) = -m + polarShift
            (Sum.inr (r ≫ p ≫ h) : Input (e ⁻¹ᵁ U K 2) (actionPolarOpen e b) T) k -
            polarShift (restrictInput _ _ r c.first) i -
            polarShift (restrictInput _ _ r c.secondInput) j := by
  intro s w x y
  obtain ⟨D,hD,hz⟩ := actualUUV e a b he image h x y
  obtain ⟨B,p,hp,cover,hu⟩ := actualUUVBasic L D
  obtain ⟨z,law⟩ := hz p hu
  let c : Correction (e ⁻¹ᵁ U K 2) (actionPolarOpen e b) (𝟙 C.variety.left) (pullback.fst C.variety.hom C.variety.hom) (pullback.snd C.variety.hom C.variety.hom) B :=
    { first := .inl (p ≫ f)
      secondInput := .inl (p ≫ g)
      first_eq := by simp only [foot,Category.assoc,hf,Category.comp_id,← hp]
      second_eq := by simp only [foot,Category.assoc,hg,Category.comp_id,← hp]
      value := z }
  refine ⟨D,fun φ => hD φ,B,p,c,hp,cover,rfl,rfl,?_⟩
  intro T r φ m i j k ψ hm hk
  simp only [c,restrictInput,polarShift,sub_zero]
  dsimp only [ψ,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,RingHom.comp_apply] at hm hk
  exact law (φ.comp r.appTop.hom) m k hm hk

#print axioms actualUUVBase
end Q484.HeightFull
