import JMapSevenN6OriginalFrameGrowth
import JMapSevenN6RestrictedCharacterGrowth
import Q484.Geometry.SpecFamily
import Q484.Arch.ExponentialCover
import Q484.PositiveSection.Compact
import Q484.Geometry.AmbientCompact
import Q484.Geometry.AmbientT2
import Q484.Geometry.PointContinuity
open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped CategoryTheory.MonObj Classical
namespace Q484.Projection
open Q484.Geometry ProjectiveChart Q484.PositiveSection Q484.Arch
  Q484.Readout Q484.TangentBase Q484.Spread
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

attribute [local instance] fieldPointTopology VectorExtension.ambientTopology

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} {n : ℕ}

theorem n6SameSectionPole (hexp : complexExponential E exp)
    (onto : Function.Surjective exp)
    (C : E.parameters (Fin n)) (good : E.goodParameters C)
    (P : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (ker : ∀ z : Fin n → ℂ, exp (P z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    {J : Type} [Fintype J] [DecidableEq J]
    (e : A.variety.left ⟶ space J K) [IsClosedImmersion e] (i : J)
    (he : e ≫ projection J K = A.variety.hom)
    (L : A.variety.left.Modules) (t : J → Γ(L,⊤))
    (hd : e ⁻¹ᵁ U K i = n6SectionStalkOpen L (t i))
    (hr : ∀ j, e.appLE (U K i) (n6SectionStalkOpen L (t i)) hd.ge
      (sectionEquiv K i (ratio K i j)) = n6SectionRatio L t i j)
    (s : (e ⁻¹ᵁ U K i).toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = (e ⁻¹ᵁ U K i).ι) :
    (∃ (d : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ (m : Fin n → ℤ) (M eta : ℝ), 0 ≤ M → 0 < eta →
      (∀ k, ‖(m k : ℂ)‖ ≤ M) → ∀ φ : Γ(A.variety.left,e ⁻¹ᵁ U K i) →ₐ[K] ℂ,
        eta ≤ ‖frame (fun j => n6SectionRatioRes L t i j hd.le) φ‖ →
        let z := character P exp m (E.chartLiftPoint ((affine_U K i).preimage e)
          (n6FrameBase A.variety _ ((affine_U K i).preimage e)) s hs φ)
        ‖z‖ ≤ Real.exp (B * M * (eta ^ d)⁻¹) ∧
          Real.posLog ‖z‖ ≤ B * M * (eta ^ d)⁻¹) ∧
    (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (φ : X → (Γ(A.variety.left,e ⁻¹ᵁ U K i) →ₐ[K] ℂ)),
      (∀ v, Continuous (fun x => φ x v)) →
      ∃ (I : Type) (_ : Fintype I) (T : I → Set X) (l : I → Fin n → X → ℂ),
        (∀ a, IsCompact (T a)) ∧ (∀ x, ∃ a, x ∈ T a) ∧
        (∀ a k, ContinuousOn (l a k) (T a)) ∧
        (∀ a x, x ∈ T a → exp (P (fun k => l a k x)) =
          E.chartLiftPoint ((affine_U K i).preimage e)
            (n6FrameBase A.variety _ ((affine_U K i).preimage e)) s hs (φ x)) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ a k x, x ∈ T a → ‖l a k x‖ ≤ B) ∧
    ∀ (D : A.variety.left.Opens) (le : D ≤ e ⁻¹ᵁ U K i),
      ∃ ρ : Γ(A.variety.left,e ⁻¹ᵁ U K i) →ₐ[K] Γ(A.variety.left,D),
        (∀ v, ρ v = A.variety.left.presheaf.map (homOfLE le).op v) ∧
        ∀ {Z : Type} [Fintype Z] (G : Z → Γ(A.variety.left,D)),
          Function.Surjective (MvPolynomial.aeval (R := K) G) →
          ∃ (d : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ (m : Fin n → ℤ) (M eta : ℝ), 0 ≤ M → 0 < eta →
            (∀ k, ‖(m k : ℂ)‖ ≤ M) → ∀ φ : Γ(A.variety.left,D) →ₐ[K] ℂ,
              eta ≤ ‖frame G φ‖ →
              let z := character P exp m (E.chartLiftPoint ((affine_U K i).preimage e)
                (n6FrameBase A.variety _ ((affine_U K i).preimage e)) s hs (φ.comp ρ))
              ‖z‖ ≤ Real.exp (B * M * (eta ^ d)⁻¹) ∧
                Real.posLog ‖z‖ ≤ B * M * (eta ^ d)⁻¹ := by
  refine ⟨n6OriginalFrameGrowth hexp onto C good P ker e i he L t hd hr s hs, ?_, ?_⟩
  · intro X top comp sep φ hφ
    letI := E.ambientT2Space ℂ
    letI := E.ambientLocallyCompactSpace (L := ℂ)
    let b : X → E.ambientPoints ℂ := fun x =>
      E.chartLiftPoint ((affine_U K i).preimage e)
        (n6FrameBase A.variety _ ((affine_U K i).preimage e)) s hs (φ x)
    have hb : Continuous b :=
      (fieldPoint_map_continuous ℂ (E.chartLift ((affine_U K i).preimage e)
        (n6FrameBase A.variety _ ((affine_U K i).preimage e)) s hs)).comp
          (specFamily_continuous φ hφ)
    obtain ⟨I,fI,T,l,hT,cov,hl,eq⟩ := hexp.compactLift onto C good P b hb
    exact ⟨I,fI,T,l,hT,cov,hl,eq,compact_bounds T hT l hl⟩
  intro D le
  let ρ : Γ(A.variety.left,e ⁻¹ᵁ U K i) →ₐ[K] Γ(A.variety.left,D) :=
    { (A.variety.left.presheaf.map (homOfLE le).op).hom with
      commutes' := fun a => by
        have eq : ((Scheme.ΓSpecIso (.of K)).inv ≫ A.variety.hom.appLE ⊤ (e ⁻¹ᵁ U K i) (by simp)) ≫
            A.variety.left.presheaf.map (homOfLE le).op =
            (Scheme.ΓSpecIso (.of K)).inv ≫ A.variety.hom.appLE ⊤ D (by simp) := by
          rw [Category.assoc, Scheme.Hom.appLE_map]
        exact ConcreteCategory.congr_hom eq a }
  refine ⟨ρ,fun _ => rfl,?_⟩
  intro Z fZ G hG
  have hc : CommRingCat.ofHom
      ((e.app (U K i)).hom.comp ((chartEquiv K i).toRingHom.comp MvPolynomial.C)) =
      CommRingCat.ofHom (algebraMap K Γ(A.variety.left, e ⁻¹ᵁ U K i)) :=
    Spec.map_injective ((chartPullback_projection A.variety e he i).symm.trans
      (n6FrameBase A.variety _ ((affine_U K i).preimage e)))
  let q : poly K i →ₐ[K] Γ(A.variety.left,e ⁻¹ᵁ U K i) :=
    { (e.app (U K i)).hom.comp (chartEquiv K i).toRingHom with
      commutes' := fun a => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc) a }
  obtain ⟨d,B,hB,hf⟩ := Q484.PackSeven.n6RestrictedCharacterGrowth hexp onto C good P ker
    e i he (n6FrameBase A.variety _ ((affine_U K i).preimage e)) q (fun _ => rfl)
    s hs D le ρ (fun _ => rfl) G hG
  refine ⟨d,B,hB,?_⟩
  intro m M eta hM heta hm φ hφ z
  have hz : ‖z‖ ≤ Real.exp (B * M * (eta ^ d)⁻¹) := hf m M eta hM heta hm φ hφ
  refine ⟨hz, (Real.posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg z)) hz).trans ?_⟩
  rw [Real.posLog_apply, Real.log_exp]
  exact max_le (by positivity) le_rfl

#print axioms n6SameSectionPole
end Q484.Projection
