import Q484.SingleCrystal.ChainGridPlaces
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.Main Q484.Scales Q484.Projection.ProjectiveChart
set_option maxHeartbeats 2200000
theorem chainGridFamily {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ Idx : Type} [Fintype ρ] [Fintype Idx]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    {M : Type} [Fintype M] (P : M → E.points) (c : E.parameters (Fin 2)) (hc : E.goodParameters c)
    (bost : bostPeriods E) (f : A.variety.left ⟶ space Idx K) (i : Idx)
    (hi : f ⁻¹ᵁ U K i ≠ ⊥) (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k) :
    ∃ w : ℕ, ∀ᶠ j : ℕ in atTop,
      let N := m j ^ k
      let R := smoothR (m j)
      ∀ [NeZero N] {L : Type} [Field L] [Algebra K L] (ψ : L →ₐ[K] ℂ)
        (Q : M → fieldRows E.total L) (label : (Fin 2 → ZMod N) →+ fieldRows E.total L),
        (∀ a, N • Q a = restrictPoints E.total (fieldPointArrow K L) (P a)) → Function.Injective label →
        ∃ bad : M → Finset (FullGrid (Fin 2) N),
          ∀ a, (bad a).card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin 2) N) ∧
          ∀ x ∉ bad a, chartKeep C (Q a) label x ∧ rowHeight C (Q a) label x ψ.toRingHom * 2^2 ≤ R^w := by
  classical
  choose w hw using fun a => chainGridPlaces C (P a) c hc bost f i hi hC h hk
  refine ⟨∑ a, w a,?_⟩
  filter_upwards [Filter.eventually_all.mpr hw,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with j hj hR
  intro N R _ L _ _ ψ Q label hQ hinj
  choose bad hb hg using fun a => hj a ψ (Q a) label (hQ a) hinj
  refine ⟨bad,fun a => ⟨hb a,?_⟩⟩
  intro x hx
  exact ⟨(hg a x hx).1,(hg a x hx).2.trans (pow_le_pow_right₀ (show 1 ≤ R from hR)
    (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)))⟩
#print axioms chainGridFamily
end Q484.Readout
