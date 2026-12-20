import Q484.HeightFull.ActualUUVBase
import Q484.HeightFull.ActualPolarLawChart
import Q484.HeightFull.ActualPolarLawPull
import Q484.HeightFull.ActualVectorAtlasGroupPull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.AddGraph Q484.Main
namespace Q484.HeightFull
open ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option Elab.async false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (a b : K)
    {W : A.variety.left.Opens}
set_option quotPrecheck false
local notation "σ" => A.variety.hom
local notation "V₀" => (actionPolarOpen e b)

theorem actualUVUBasic {T : Scheme.{0}} (L : T.Opens) (s x d : Γ(L.toScheme,⊤)) :
    ∃ (B : T.Opens) (p : B.toScheme ⟶ L.toScheme), p ≫ L.ι = B.ι ∧
      IsUnit (p.appTop (1-x*s*d)) ∧
      ∀ w : Spec (.of ℂ) ⟶ L.toScheme, w.appTop s = 0 →
        ∃ t : Spec (.of ℂ) ⟶ B.toScheme, t ≫ B.ι = w ≫ L.ι := by
  let D := 1-x*s*d
  obtain ⟨B,p,hp,mem,unit⟩ := actualUUVBasic L D
  refine ⟨B,p,hp,unit,?_⟩
  intro w hs
  have hu : IsUnit (w.appTop D) := by simp [D,hs]
  have incl : Set.range (w ≫ L.ι) ⊆ Set.range B.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    apply mem (w z)
    change z ∈ w ⁻¹ᵁ L.toScheme.basicOpen D
    rw [Scheme.preimage_basicOpen_top]
    apply ((Spec (.of ℂ)).mem_basicOpen (w.appTop D) z (by trivial)).mpr
    exact hu.map ((Spec (.of ℂ)).presheaf.germ ⊤ z (by trivial)).hom
  exact ⟨_,IsOpenImmersion.lift_fac B.ι (w ≫ L.ι) incl⟩

theorem actualVUUAxis {L : (pullback σ σ).Opens}
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b))
    (v : L.toScheme ⟶ (V₀).toScheme) (u : L.toScheme ⟶ W.toScheme)
    (hv : v ≫ (V₀).ι = L.ι ≫ pullback.fst σ σ)
    (hu : u ≫ W.ι = L.ι ≫ pullback.snd σ σ)
    (x y : Γ(W.toScheme,⊤)) :
    let s := v.appTop (actionPolarParam e b)
    let w := v.appTop ((vectorOpenLE A (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2))
    ∃ (B : (pullback σ σ).Opens) (p : B.toScheme ⟶ L.toScheme)
      (c : BaseCorrection W V₀ σ B),
      p ≫ L.ι = B.ι ∧ c.first = .inr (p ≫ v) ∧ c.secondInput = .inl (p ≫ u) ∧
      (∃ t, c.value = p.appTop s*t) ∧
      (∀ (φ : Γ(B.toScheme,⊤) →+* ℂ) (m r : ℂ),
        m*(φ (p.appTop s)-φ (p.appTop (u.appTop x))*φ (p.appTop w)) =
          -1-φ (p.appTop (u.appTop y))*φ (p.appTop w) →
        φ (p.appTop s)*r = 1 → -m-r = φ c.value) ∧
      ∀ z : Spec (.of ℂ) ⟶ L.toScheme, z.appTop s = 0 →
        ∃ t : Spec (.of ℂ) ⟶ B.toScheme, t ≫ B.ι = z ≫ L.ι := by
  intro s w
  obtain ⟨d,hd,t,ht⟩ := actualPolarLawChart e a b he image
  obtain ⟨B,p,hp,unit,mem⟩ := actualUVUBasic L s (u.appTop x) (v.appTop d)
  have hw : p.appTop w = (p.appTop s)^2*p.appTop (v.appTop d) := by
    dsimp only [w,s]
    simp only [hd,map_mul,map_pow]
  have hdiv : ∃ t', p.appTop (v.appTop d) = p.appTop s*t' := by
    refine ⟨p.appTop (v.appTop t),?_⟩
    simp only [ht,map_mul,s]
  simp only [map_sub,map_one,map_mul] at unit
  obtain ⟨q,hq,law⟩ := actualPolarLawPull _ _ _ _ (p.appTop (u.appTop y)) hw hdiv unit
  refine ⟨B,p,⟨.inr (p ≫ v),.inl (p ≫ u),?_,?_,q⟩,hp,rfl,rfl,hq,fun φ m r => law φ m r,mem⟩
  · simp only [foot,Category.comp_id]
    rw [Category.assoc,hv,← Category.assoc,hp]
  · simp only [foot,Category.comp_id]
    rw [Category.assoc,hu,← Category.assoc,hp]
#print axioms actualVUUAxis

theorem actualUVUAxis {L : (pullback σ σ).Opens}
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b))
    (v : L.toScheme ⟶ (V₀).toScheme) (u : L.toScheme ⟶ W.toScheme)
    (hv : v ≫ (V₀).ι = L.ι ≫ pullback.snd σ σ)
    (hu : u ≫ W.ι = L.ι ≫ pullback.fst σ σ)
    (x y : Γ(W.toScheme,⊤)) :
    let s := v.appTop (actionPolarParam e b)
    let w := v.appTop ((vectorOpenLE A (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2))
    ∃ (B : (pullback σ σ).Opens) (p : B.toScheme ⟶ L.toScheme)
      (c : BaseCorrection W V₀ σ B),
      p ≫ L.ι = B.ι ∧ c.first = .inl (p ≫ u) ∧ c.secondInput = .inr (p ≫ v) ∧
      (∃ t, c.value = p.appTop s*t) ∧
      (∀ (φ : Γ(B.toScheme,⊤) →+* ℂ) (m r : ℂ),
        m*(φ (p.appTop s)-φ (p.appTop (u.appTop x))*φ (p.appTop w)) =
          -1-φ (p.appTop (u.appTop y))*φ (p.appTop w) →
        φ (p.appTop s)*r = 1 → -m-r = φ c.value) ∧
      ∀ z : Spec (.of ℂ) ⟶ L.toScheme, z.appTop s = 0 →
        ∃ t : Spec (.of ℂ) ⟶ B.toScheme, t ≫ B.ι = z ≫ L.ι := by
  intro s w
  obtain ⟨d,hd,t,ht⟩ := actualPolarLawChart e a b he image
  obtain ⟨B,p,hp,unit,mem⟩ := actualUVUBasic L s (u.appTop x) (v.appTop d)
  have hw : p.appTop w = (p.appTop s)^2*p.appTop (v.appTop d) := by
    dsimp only [w,s]
    simp only [hd,map_mul,map_pow]
  have hdiv : ∃ t', p.appTop (v.appTop d) = p.appTop s*t' := by
    refine ⟨p.appTop (v.appTop t),?_⟩
    simp only [ht,map_mul,s]
  simp only [map_sub,map_one,map_mul] at unit
  obtain ⟨q,hq,law⟩ := actualPolarLawPull _ _ _ _ (p.appTop (u.appTop y)) hw hdiv unit
  refine ⟨B,p,⟨.inl (p ≫ u),.inr (p ≫ v),?_,?_,q⟩,hp,rfl,rfl,hq,fun φ m r => law φ m r,mem⟩
  · simp only [foot,Category.comp_id]
    rw [Category.assoc,hu,← Category.assoc,hp]
  · simp only [foot,Category.comp_id]
    rw [Category.assoc,hv,← Category.assoc,hp]
#print axioms actualUVUAxis
end Q484.HeightFull
