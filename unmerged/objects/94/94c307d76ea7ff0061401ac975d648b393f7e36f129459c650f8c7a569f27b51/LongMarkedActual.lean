import Q484.HeightFull.LongMarkedMatch
namespace Q484.HeightFull
open Q484.Local Q484.Height.MarkedProjection Q484.Height NumberField WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 3000000
variable {I L : Type} [Fintype I] {K : I → Type} [∀ i, Fintype (K i)]
    [Field L] [NumberField L]

theorem longMarkedActual (g₂ g₃ : I → L) (u t : ∀ i, K i → L) :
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
      ∀ (E : WeierstrassCurve F) [E.IsElliptic], v E.a₁ ≤ 1 → v E.a₂ ≤ 1 → v E.a₃ ≤ 1 →
      let D := fun i => markedShort (algebraMap L F (g₂ i)) (algebraMap L F (g₃ i))
      ∀ [∀ i, (D i).IsElliptic]
        (h4 : ∀ i, (D i).a₄ = -E.c₄/48) (h6 : ∀ i, (D i).a₆ = -E.c₆/864),
      let f := fun i => (gridModelEquiv E.toAffine (D i) rfl rfl rfl (h4 i) (h6 i)).symm
      let P := fun i => f i (Point.some _ _ (h i))
      let T := fun i j => f i (Point.some _ _ (k i j))
      (∀ i, v (markedX (P i)) ≤ Real.exp r) →
      (∀ i j, v (markedX (P i + T i j)) ≤ Real.exp r ∧
              v (markedX (P i - T i j)) ≤ Real.exp r) →
      (∀ z, markedCurveOutputs a z → v z ≤
        Real.exp (4*(Real.log ((v (M:F))⁻¹)+(Real.log ((v (12:F))⁻¹)+r)))) ∧
      ∀ {Cp : Type} [NormedField Cp] (q : ℕ) [Fact q.Prime] [NormedAlgebra ℚ_[q] Cp]
        (σ : F →+* Cp) (s : ℝ), 0 ≤ s → (∀ z, v z ^ s = ‖σ z‖) →
        ∀ z, markedCurveOutputs a z → ‖σ z‖ ≤
          Real.exp (4*(Real.log (‖(M:ℚ_[q])‖⁻¹)+(Real.log (‖(12:ℚ_[q])‖⁻¹)+r*s))) := by
  obtain ⟨M,C,hM,hC,all⟩ := longMarkedCurve g₂ g₃ u t
  refine ⟨M,C,hM,hC,?_⟩
  intro F _ _ _ a hu h k hx hn xp xm
  obtain ⟨arch,fin⟩ := all F a hu h k hx hn
  refine ⟨arch,?_⟩
  intro v r hr E _ h₁ h₂ h₃ D inst h4 h6 f P T hw hpt
  apply fin v r hr E h₁ h₂ h₃
  have matchX (i : I) (j : K i) := longMarkedMatch E.toAffine (D i) rfl rfl rfl
    (h4 i) (h6 i) (h i) (k i j) (hx i j)
  rintro z (⟨i,rfl⟩|⟨i,j,rfl|rfl⟩)
  · exact hw i
  · rw [(matchX i j).1]; exact (hpt i j).1
  · rw [(matchX i j).2]; exact (hpt i j).2
#print axioms longMarkedActual
end Q484.HeightFull
