import JMapSevenN6SectionClosedImmersion
import Q484.Geometry.AffineGrowth
import Q484.Projection.ChartPullback
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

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

private theorem n6FrameOmit {K R J : Type} [Field K] [Algebra K ℂ]
    [CommRing R] [Algebra K R] [Fintype J] [DecidableEq J]
    (i : J) (z : J → R) (φ : R →ₐ[K] ℂ) :
    ‖frame z φ‖ ≤ ‖frame (fun k : {j : J // j ≠ i} => z k.val) φ‖ := by
  let v : {j : J // j ≠ i} → J := Subtype.val
  have h : ∑ k, ‖φ (z (v k))‖ ^ 2 ≤ ∑ j, ‖φ (z j)‖ ^ 2 := by
    calc
      _ = ∑ j ∈ Finset.univ.image v, ‖φ (z j)‖ ^ 2 :=
        (Finset.sum_image (show Function.Injective v from Subtype.val_injective).injOn).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
  unfold frame
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (add_le_add le_rfl h))

theorem n6FrameBase {K : Type} [Field K] (Y : Over (Spec (.of K)))
    (V : Y.left.Opens) (hv : IsAffineOpen V) :
    hv.isoSpec.inv ≫ V.ι ≫ Y.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y.left,V))) := by
  rw [← Category.assoc]
  exact sectionAlgebra_fromSpec (A := Y) V hv

private theorem n6FrameRatios {K J : Type} [Field K] (Y : Over (Spec (.of K)))
    (e : Y.left ⟶ space J K) [IsClosedImmersion e] (he : e ≫ projection J K = Y.hom)
    (i : J) (L : Y.left.Modules) (t : J → Γ(L,⊤))
    (hd : e ⁻¹ᵁ U K i = n6SectionStalkOpen L (t i))
    (hr : ∀ j, e.appLE (U K i) (n6SectionStalkOpen L (t i)) hd.ge
      (sectionEquiv K i (ratio K i j)) = n6SectionRatio L t i j) :
    ∃ q : poly K i →ₐ[K] Γ(Y.left,e ⁻¹ᵁ U K i),
      (∀ p, q p = e.app (U K i) (chartEquiv K i p)) ∧
      ∀ k : {j : J // j ≠ i}, q (X k) = n6SectionRatioRes L t i k.val hd.le := by
  have hc : CommRingCat.ofHom
      ((e.app (U K i)).hom.comp ((chartEquiv K i).toRingHom.comp C)) =
      CommRingCat.ofHom (algebraMap K Γ(Y.left, e ⁻¹ᵁ U K i)) :=
    Spec.map_injective ((chartPullback_projection Y e he i).symm.trans
      (n6FrameBase Y _ ((affine_U K i).preimage e)))
  let q : poly K i →ₐ[K] Γ(Y.left,e ⁻¹ᵁ U K i) :=
    { (e.app (U K i)).hom.comp (chartEquiv K i).toRingHom with
      commutes' := fun a => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc) a }
  refine ⟨q,fun _ => rfl,?_⟩
  intro k
  change e.app (U K i) (chartEquiv K i (X k)) = _
  unfold n6SectionRatioRes
  rw [chartEquiv_X, ← hr]
  have h : e.appLE (U K i) (n6SectionStalkOpen L (t i)) hd.ge ≫
      Y.left.presheaf.map (homOfLE hd.le).op = e.app (U K i) := by
    rw [Scheme.Hom.appLE_map, Scheme.Hom.appLE_eq_app]
  exact (ConcreteCategory.congr_hom h (sectionEquiv K i (ratio K i k.val))).symm

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} {n : ℕ}

theorem n6OriginalFrameGrowth (hexp : complexExponential E exp)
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
    ∃ (d : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ (m : Fin n → ℤ) (M eta : ℝ), 0 ≤ M → 0 < eta →
      (∀ k, ‖(m k : ℂ)‖ ≤ M) → ∀ φ : Γ(A.variety.left,e ⁻¹ᵁ U K i) →ₐ[K] ℂ,
        eta ≤ ‖frame (fun j => n6SectionRatioRes L t i j hd.le) φ‖ →
        let z := character P exp m (E.chartLiftPoint ((affine_U K i).preimage e)
          (n6FrameBase A.variety _ ((affine_U K i).preimage e)) s hs φ)
        ‖z‖ ≤ Real.exp (B * M * (eta ^ d)⁻¹) ∧
          Real.posLog ‖z‖ ≤ B * M * (eta ^ d)⁻¹ := by
  obtain ⟨q,hq,hx⟩ := n6FrameRatios A.variety e he i L t hd hr
  obtain ⟨d,B,hB,bound⟩ := affine_section_growth hexp onto C good P ker e i he
    (n6FrameBase A.variety _ ((affine_U K i).preimage e)) q hq s hs
  refine ⟨d,B,hB,?_⟩
  intro m M eta hM heta hm φ hφ z
  have hη : eta ≤ ‖frame (fun k => q (X k)) φ‖ := by
    simp only [hx]
    exact hφ.trans (n6FrameOmit i (fun j => n6SectionRatioRes L t i j hd.le) φ)
  have hz : ‖z‖ ≤ Real.exp (B * M * (eta ^ d)⁻¹) := bound m M eta hM heta hm φ hη
  refine ⟨hz, (Real.posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg z)) hz).trans ?_⟩
  rw [Real.posLog_apply, Real.log_exp]
  exact max_le (by positivity) le_rfl

#print axioms n6OriginalFrameGrowth
end Q484.Projection
