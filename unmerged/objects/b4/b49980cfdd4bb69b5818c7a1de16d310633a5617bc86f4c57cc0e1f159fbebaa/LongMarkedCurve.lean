import Q484.HeightFull.LongMarkedPrice
namespace Q484.HeightFull
open Q484.Local Q484.Height.MarkedProjection Q484.Height NumberField WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 3000000
variable {I L : Type} [Fintype I] {K : I → Type} [∀ i, Fintype (K i)]
    [Field L] [NumberField L]

theorem longMarkedCurve (g₂ g₃ : I → L) (u t : ∀ i, K i → L) :
    ∃ (M : ℕ) (C : ℝ), 0 < M ∧ 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
    (a : Values (F:=F) K)
    (hu : ∀ i j, a.U i j = algebraMap L F (u i j))
    (h : ∀ i, (markedShort (algebraMap L F (g₂ i)) (algebraMap L F (g₃ i))).Nonsingular
      (a.W i) (a.W' i/2))
    (k : ∀ i j, (markedShort (algebraMap L F (g₂ i)) (algebraMap L F (g₃ i))).Nonsingular
      (algebraMap L F (u i j)) (algebraMap L F (t i j)/2))
    (hx : ∀ i j, a.W i ≠ algebraMap L F (u i j))
    (hn : ∀ i j, (2:ℕ) • Point.some _ _ (k i j) ≠ 0),
    let xp := fun i j => markedX (Point.some _ _ (h i) + Point.some _ _ (k i j))
    let xm := fun i j => markedX (Point.some _ _ (h i) - Point.some _ _ (k i j))
    (∀ (v : InfinitePlace F) (r : ℝ), 0 ≤ r →
      (∀ z, markedAbscissas a xp xm z → v z ≤ Real.exp r) →
      ∀ z, markedCurveOutputs a z → v z ≤ Real.exp (4*(C+r))) ∧
    ∀ (v : FinitePlace F) (r : ℝ), 0 ≤ r →
      ∀ E : WeierstrassCurve F, v E.a₁ ≤ 1 → v E.a₂ ≤ 1 → v E.a₃ ≤ 1 →
      (∀ z, markedAbscissas a xp xm z → v (z - E.b₂/12) ≤ Real.exp r) →
      (∀ z, markedCurveOutputs a z → v z ≤
        Real.exp (4*(Real.log ((v (M:F))⁻¹)+(Real.log ((v (12:F))⁻¹)+r)))) ∧
      ∀ {Cp : Type} [NormedField Cp] (q : ℕ) [Fact q.Prime] [NormedAlgebra ℚ_[q] Cp]
        (σ : F →+* Cp) (s : ℝ), 0 ≤ s → (∀ z, v z ^ s = ‖σ z‖) →
        ∀ z, markedCurveOutputs a z → ‖σ z‖ ≤
          Real.exp (4*(Real.log (‖(M:ℚ_[q])‖⁻¹)+(Real.log (‖(12:ℚ_[q])‖⁻¹)+r*s))) := by
  obtain ⟨M,C,hM,hC,all⟩ := markedActualCurve g₂ g₃ u t
  refine ⟨M,C,hM,hC,?_⟩
  intro F _ _ _ a hu h k hx hn xp xm
  obtain ⟨_,arch,fin⟩ := all F a hu h k hx hn
  refine ⟨arch,?_⟩
  intro v r hr E h₁ h₂ h₃ hlong
  obtain ⟨hR,hx',_⟩ := longMarkedPrice v E h₁ h₂ h₃ hr
  have hshort := fin v _ hR (fun z hz => by
    simpa only [sub_add_cancel] using hx' _ (hlong z hz))
  refine ⟨hshort.1,?_⟩
  intro Cp _ q _ _ σ s hs hσ z hz
  have ht := hshort.2 q σ s hs hσ z hz
  have hd : Real.log ((v (12:F))⁻¹)*s = Real.log (‖(12:ℚ_[q])‖⁻¹) := by
    simpa using integerLog_receive q 12 (by decide) v σ s hσ
  rw [add_mul,hd] at ht
  exact ht
#print axioms longMarkedCurve
end Q484.HeightFull
