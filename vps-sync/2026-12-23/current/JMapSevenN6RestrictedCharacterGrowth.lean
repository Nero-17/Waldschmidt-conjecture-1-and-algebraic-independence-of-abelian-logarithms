import Q484.Geometry.AffineGrowth
import Q484.PositiveSection.FW
import Q484.Projection.Retained

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped Classical
namespace Q484.PackSeven
open Q484.Geometry Q484.Projection.ProjectiveChart Q484.PositiveSection Q484.Arch
  Q484.Readout Q484.TangentBase Q484.Spread
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem restrictGrowth6 {K B R I Z : Type} [Field K] [Algebra K ℂ]
    [CommRing B] [CommRing R] [Algebra K B] [Algebra K R] [Fintype I] [Fintype Z]
    {n : ℕ} (z : I → B) (ρ : B →ₐ[K] R) (g : I → R) (hg : ∀ i, ρ (z i) = g i)
    (G : Z → R) (hG : Function.Surjective (aeval G : MvPolynomial Z K →ₐ[K] R))
    (f : (Fin n → ℤ) → (B →ₐ[K] ℂ) → ℂ) (hf : growth19 z f) :
    growth19 G (fun m φ => f m (φ.comp ρ)) := by
  obtain ⟨C,hC,d,bound⟩ := Q484.Projection.frameGrowth (F := K) G (aeval G) hG
    (fun k => by simp) g
  obtain ⟨b,A,hA,hf⟩ := hf
  let H := 1 + (Fintype.card I : ℝ)*C
  have hH : 0 < H := by unfold H; positivity
  refine ⟨d*b,A*H^b,by positivity,?_⟩
  intro m M eta hM heta hm φ hφ
  have h1 := hφ.trans (Q484.Projection.unit_frame G φ)
  have hpow : 1 ≤ (eta⁻¹)^d := one_le_pow₀ ((one_le_inv₀ heta).mpr h1)
  have pt (i : I) : ‖(φ.comp ρ) (z i)‖ ≤ C*(eta⁻¹)^d := by
    rw [AlgHom.comp_apply,hg]
    exact bound eta heta h1 φ hφ i
  have hb : ‖frame z (φ.comp ρ)‖⁻¹ ≤ H*(eta⁻¹)^d := by
    refine (frame_bound z (φ.comp ρ)).trans ?_
    calc
      _ ≤ (eta⁻¹)^d + ∑ _i : I, C*(eta⁻¹)^d :=
        add_le_add hpow (Finset.sum_le_sum fun i _ => pt i)
      _ = H*(eta⁻¹)^d := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        unfold H
        ring
  have hp := norm_pos_iff.mpr (frame_ne z (φ.comp ρ))
  refine (hf m M _ hM hp hm (φ.comp ρ) le_rfl).trans (Real.exp_le_exp.mpr ?_)
  rw [← inv_pow]
  calc
    _ ≤ A*M*(H*(eta⁻¹)^d)^b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb b) (by positivity)
    _ = _ := by rw [mul_pow,← pow_mul,inv_pow]; ring

open scoped CategoryTheory.MonObj

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} {n : ℕ}

theorem n6RestrictedCharacterGrowth (hexp : complexExponential E exp)
    (onto : Function.Surjective exp)
    (C : E.parameters (Fin n)) (good : E.goodParameters C)
    (P : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (ker : ∀ z : Fin n → ℂ, exp (P z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    {J : Type} [Fintype J] [DecidableEq J]
    (e : A.variety.left ⟶ space J K) [IsClosedImmersion e] (i : J)
    (he : e ≫ projection J K = A.variety.hom)
    [al : Algebra K Γ(A.variety.left, e ⁻¹ᵁ U K i)]
    (hbase : ((affine_U K i).preimage e).isoSpec.inv ≫ (e ⁻¹ᵁ U K i).ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left, e ⁻¹ᵁ U K i))))
    (q : poly K i →ₐ[K] Γ(A.variety.left, e ⁻¹ᵁ U K i))
    (hq : ∀ p, q p = e.app (U K i) (chartEquiv K i p))
    (s : (e ⁻¹ᵁ U K i).toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = (e ⁻¹ᵁ U K i).ι)
    (D : A.variety.left.Opens) (hD : D ≤ e ⁻¹ᵁ U K i)
    [Algebra K Γ(A.variety.left,D)]
    (ρ : Γ(A.variety.left,e ⁻¹ᵁ U K i) →ₐ[K] Γ(A.variety.left,D))
    (hρ : ∀ u, ρ u = A.variety.left.presheaf.map (homOfLE hD).op u)
    {Z : Type} [Fintype Z] (G : Z → Γ(A.variety.left,D))
    (hG : Function.Surjective (aeval G : MvPolynomial Z K →ₐ[K] Γ(A.variety.left,D))) :
    growth19 G (fun m φ => character P exp m
      (E.chartLiftPoint ((affine_U K i).preimage e) hbase s hs (φ.comp ρ))) := by
  exact restrictGrowth6 (fun k => q (X k)) ρ
    (fun k => A.variety.left.presheaf.map (homOfLE hD).op (q (X k)))
    (fun k => hρ (q (X k))) G hG
    (fun m ψ => character P exp m
      (E.chartLiftPoint ((affine_U K i).preimage e) hbase s hs ψ))
    (affine_section_growth hexp onto C good P ker e i he hbase q hq s hs)

#print axioms n6RestrictedCharacterGrowth
end Q484.PackSeven
