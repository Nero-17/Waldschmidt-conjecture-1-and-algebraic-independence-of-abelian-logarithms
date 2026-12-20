import Q484.HeightFull.VectorSection
import Q484.HeightFull.MarkedVectorCombined
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {K I : Type} [Field K] [NumberField K] [Fintype I] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (k : Fin E.degree) (R : I → E.points)

include he hs in
theorem markedVectorSection (A₀ : Fin 5 → K) (hcurve : VectorAffineModel e A₀) {D : ℝ} (hD : 0 ≤ D) :
    ∃ (M : I → ℕ) (d C : I → ℝ) (P : ℕ) (G H : ℝ),
      (∀ t, 0 < M t) ∧ (∀ t, 0 ≤ d t) ∧ (∀ t, 0 ≤ C t) ∧ 0 < P ∧ 0 ≤ G ∧ 0 ≤ H ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
    ∀ {J : I → Type}
      (a : Values (F := F) J) (Y : I → E.ambientPoints F) (n j : ℕ), 0 < n → j ≤ n →
      (∀ t, n • Y t = j • restrictPoints E.total (fieldPointArrow K F) (R t)) →
      ∀ (hy : ∀ t, (E.project _ (Y t)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2),
      (∀ t, a.B t = vectorAt E (Y t) (sectionValueAt E e s 2 (E.project _ (Y t)) (hy t)) k) →
      let x := fun t => pivotRatios e 2 (E.project _ (Y t)) (hy t)
      let X := fun t => x t 0
      (jointEnvelope (fun z => ∃ t, X t = z) D → jointEnvelope (fun z => ∃ t, a.B t = z) (Fintype.card I * (H * (1 + Real.log n)))) ∧
      (∀ (v : InfinitePlace F) (r : ℝ), 0 ≤ r → (∀ t, v (X t) ≤ Real.exp r) →
        ∀ t, ‖v.embedding (a.B t)‖ ≤ Real.exp (C t + d t * (3*r + 2*G + 4))) ∧
      ∀ (v : FinitePlace F) (r : ℝ), 0 ≤ r → (∀ t, v (X t) ≤ Real.exp r) →
        let L := fun b : ℕ => Real.log ((v (b:F))⁻¹)
        (∀ t, v (a.B t) ≤ Real.exp (L (M t) + d t * (3*r + 2*L P + (L (M t) + L n)))) ∧
        ∀ {Cp : Type} [NormedField Cp] (q : ℕ) [Fact q.Prime] [NormedAlgebra ℚ_[q] Cp]
          (σ : F →+* Cp) (s : ℝ), 0 ≤ s → (∀ z, v z ^ s = ‖σ z‖) →
          let Lq := fun b : ℕ => Real.log (‖(b:ℚ_[q])‖⁻¹)
          ∀ t, ‖σ (a.B t)‖ ≤ Real.exp (Lq (M t) +
            d t * (3*(r*s) + 2*Lq P + (Lq (M t) + Lq n))) := by
  obtain ⟨B,hB⟩ := vectorSection E e s hs 2
  obtain ⟨M,d,C,P,G,H,hM,hd,hC,hP,hG,hH,loc⟩ :=
    markedVectorCombined E e he _ le_rfl (B k) R A₀ hcurve hD
  refine ⟨M,d,C,P,G,H,hM,hd,hC,hP,hG,hH,?_⟩
  intro F _ _ _ J a Y n j hn hj hY hy hb
  exact loc F a Y n j hn hj hY hy (fun t => (hb t).trans (hB F (Y t) (hy t) k))

#print axioms markedVectorSection
end Q484.HeightFull
