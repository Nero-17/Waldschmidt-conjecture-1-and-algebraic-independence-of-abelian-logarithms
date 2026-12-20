import Q484.SingleCrystal.ChainSixPlaces
import Q484.SingleCrystal.ChainGridBad
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.Main Q484.Scales Q484.Projection.ProjectiveChart
set_option maxHeartbeats 2200000
theorem chainGridPlaces {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ Idx : Type} [Fintype ρ] [Fintype Idx]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (P : E.points) (c : E.parameters (Fin 2)) (hc : E.goodParameters c)
    (bost : bostPeriods E) (f : A.variety.left ⟶ space Idx K) (i : Idx)
    (hi : f ⁻¹ᵁ U K i ≠ ⊥) (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k) :
    ∃ w : ℕ, ∀ᶠ j : ℕ in atTop,
      let N := m j ^ k
      let R := smoothR (m j)
      ∀ [NeZero N] {L : Type} [Field L] [Algebra K L] (ψ : L →ₐ[K] ℂ)
        (Q : fieldRows E.total L) (label : (Fin 2 → ZMod N) →+ fieldRows E.total L),
        N • Q = restrictPoints E.total (fieldPointArrow K L) P → Function.Injective label →
        ∃ bad : Finset (FullGrid (Fin 2) N),
          bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin 2) N) ∧
          ∀ x ∉ bad, chartKeep C Q label x ∧ rowHeight C Q label x ψ.toRingHom * 2^2 ≤ R^w := by
  obtain ⟨B,r,hB,hbr⟩ := chainPlaces C P c hc bost f i hi hC h hk (by decide)
  obtain ⟨b,hb⟩ := hbr.exists
  refine ⟨b*r+2,?_⟩
  filter_upwards [hb,(smooth_top.comp h.m_top).eventually (eventually_ge_atTop (max B 4))] with j hj hR
  intro N R _ L _ _ ψ Q label hQ hinj
  obtain ⟨s,hs,good⟩ := hj ψ Q label hQ hinj
  obtain ⟨bad,hbad,hx⟩ := chainGridBad s hs
  refine ⟨bad,hbad,?_⟩
  intro x xgood
  have hg := good x (hx x xgood).1 (hx x xgood).2
  refine ⟨hg.1,?_⟩
  have hr : 4 ≤ R := (le_max_right _ _).trans hR
  have hr1 : 1 ≤ R := by linarith
  have hbR : B ≤ R := (le_max_left _ _).trans hR
  have h0 : 0 < R := by linarith
  have hpow : ((8 * (R ^ b)⁻¹)^r)⁻¹ ≤ R^(b*r) := by
    rw [← inv_pow,pow_mul]
    apply pow_le_pow_left₀ (by positivity) _
    calc
      _ ≤ ((R^b)⁻¹)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).mpr (le_mul_of_one_le_left (by positivity) (by norm_num))
      _ = _ := inv_inv _
  have hmax : max 2 (B * ((8 * (R ^ b)⁻¹)^r)⁻¹) ≤ R^(b*r+1) := by
    rw [pow_succ,mul_comm (R^(b*r)) R]
    exact max_le ((by linarith : 2 ≤ R).trans (le_mul_of_one_le_right h0.le (one_le_pow₀ hr1)))
      (mul_le_mul hbR hpow (by positivity) h0.le)
  rw [show b*r+2=b*r+1+1 by omega,pow_succ R (b*r+1)]
  exact mul_le_mul (hg.2.trans hmax) (by norm_num; exact hr) (by positivity) (by positivity)
#print axioms chainGridPlaces
end Q484.Readout
