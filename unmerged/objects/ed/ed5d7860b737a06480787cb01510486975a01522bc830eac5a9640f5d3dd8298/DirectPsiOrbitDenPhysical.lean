import Q484.SignedFull.DirectPsiOrbitDenFinite
namespace Q484.HeightFull
open WeierstrassCurve.Affine Q484.Height.MarkedProjection Q484.Height.SigmaPeriods
open NumberField Q484.Local Q484.Smooth Q484.HeightGrid Real
open scoped Classical NumberField
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
variable {L I : Type} [Field L] [NumberField L] [Fintype I] {K : I → Type} [∀ i, Fintype (K i)]
    (g₂ g₃ : I → L)

theorem psiManyPhysicalMaskedIdeals (u t : ∀ i, K i → L) :
    ∃ (M₀ : ℕ) (H₀ : ℝ), 0 < M₀ ∧ 0 ≤ H₀ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F] {Y : Type} [Fintype Y]
      (M N : ℕ) (hM : 0 < M) (hN : 0 < N) (m : Y → ℕ)
      (Q : Y → ∀ i, Point ((markedShort (g₂ i) (g₃ i)).baseChange F))
      (P : ∀ i, K i → Point ((markedShort (g₂ i) (g₃ i)).baseChange F))
      (B : Y → I → F) (tor : Y → ∀ i, K i → F)
      (ok : Y → Prop) (good : ∀ y, ok y → ∀ i, Q y i ≠ 0 ∧ ∀ j, Q y i ≠ P i j ∧ Q y i ≠ -P i j)
      (hn : ∀ i j, (2:ℕ) • P i j ≠ 0)
      (hu : ∀ i j, markedX (P i j) = algebraMap L F (u i j))
      (ht : ∀ i j, markedY (P i j) = algebraMap L F (t i j))
      (recv : Finset (FinitePlace F)) (bad : FinitePlace F → Finset Y)
      (b d r : FinitePlace F → ℝ) (S D R H : ℝ)
      (hb : ∀ v, 0 ≤ b v) (cb : ∀ s, coefficientCost s b (fun _ => 0) ≤ S)
      (hd : ∀ v, 0 ≤ d v) (cd : ∀ s, coefficientCost s d (fun _ => 0) ≤ D)
      (hr : ∀ v, 0 ≤ r v) (cr : ∀ s, coefficientCost s r (fun _ => 0) ≤ R),
    let a := fun y => gridManyPhysical (fun i => markedShort (g₂ i) (g₃ i)) (m y) N (Q y) P (B y) (tor y)
    let x := fun y => ratio (point (ok y) (a y))
    ∀ {V : Type} (raw : Y → V → F),
    (∀ y, ok y → ∀ j, ∃ k, x y k = raw y j) →
    (∀ y, jointEnvelope (fun z => ∃ j, x y j = z) H) →
    (∀ v ∉ recv, ∀ y, y ∉ bad v → ok y →
      (∀ i, v (B y i) ≤ exp (b v)) ∧
      (∀ i, v (markedX (Q y i)) ≤ exp (r v)) ∧
      (∀ i j, v (markedX (Q y i + P i j)) ≤ exp (r v)) ∧
      (∀ i j, v (markedX (Q y i - P i j)) ≤ exp (r v)) ∧
      ∀ i j, log (max 1 (max (v (tor y i j)) (v ((tor y i j)⁻¹)))) ≤
        66*d v + 14*log ((v ((M*N:ℕ):F))⁻¹)) →
    ∃ (A : Y → Ideal (𝓞 F)) (Z : Ideal (𝓞 F)),
      (∀ y, A y ≠ ⊥) ∧ Z ≠ ⊥ ∧ (∀ y, normalizedLogNorm (A y) ≤ H) ∧
      normalizedLogNorm Z ≤ S+4*(log M₀+R)+H₀+66*D+15*log (M*N:ℕ) ∧
      (∀ y, jointEnvelope (fun z => ∃ j, (if ok y then raw y else 0) j = z) H) ∧
      (∀ y j, IdealClears (A y) ((if ok y then raw y else 0) j)) ∧
      ∀ v ∉ recv, ∀ y, y ∉ bad v → emultiplicity v.maximalIdeal.asIdeal (A y) ≤
        emultiplicity v.maximalIdeal.asIdeal Z := by
  obtain ⟨M₀,H₀,hM₀,hH₀,run⟩ := psiManyPhysicalIdeals g₂ g₃ u t
  refine ⟨M₀,H₀,hM₀,hH₀,?_⟩
  intro F _ _ _ Y _ M N hM hN m Q P B tor ok good hn hu ht recv bad b d r S D R H hb cb hd cd hr cr a x V raw sub height out
  obtain ⟨A,Z,hA,hZ,nA,nZ,clear,ord⟩ := run F M N hM hN m Q P B tor ok good hn hu ht recv bad
    b d r S D R H hb cb hd cd hr cr height out
  have select (y : Y) (j : V) : ∃ k, x y k = (if ok y then raw y else 0) j := by
    by_cases h : ok y
    · rw [if_pos h]; exact sub y h j
    · exact ⟨x₀ K, by simp [x,ratio,x₀,point,denom,h]⟩
  refine ⟨A,Z,hA,hZ,nA,nZ,?_,?_,ord⟩
  · intro y
    refine (height y).mono ?_ le_rfl
    rintro _ ⟨j,rfl⟩
    exact select y j
  · intro y j
    obtain ⟨k,hk⟩ := select y j
    rw [← hk]
    exact clear y k
#print axioms psiManyPhysicalMaskedIdeals
end Q484.HeightFull
