import Q484.SignedFull.DirectPsiOrbitDenCurve
import Q484.SignedFull.DirectPsiOrbitDenParam
import Q484.HeightFull.ChosenLocalIdeals
namespace Q484.HeightFull
open WeierstrassCurve.Affine Q484.Height.MarkedProjection Q484.Height.SigmaPeriods
open NumberField Q484.Local Q484.Smooth Q484.HeightGrid Real
open scoped Classical NumberField
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
variable {L I : Type} [Field L] [NumberField L] [Fintype I] {K : I → Type} [∀ i, Fintype (K i)]
    (g₂ g₃ : I → L)

theorem psiManyPhysicalIdeals (u t : ∀ i, K i → L) :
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
      (∀ y j, IdealClears (A y) (x y j)) ∧
      ∀ v ∉ recv, ∀ y, y ∉ bad v → emultiplicity v.maximalIdeal.asIdeal (A y) ≤
        emultiplicity v.maximalIdeal.asIdeal Z := by
  obtain ⟨M₀,hM₀,curve⟩ := psiManyPhysicalCurveFinite g₂ g₃ u t
  obtain ⟨H₀,hH₀,param⟩ := psiManyParameterFinite u t
  refine ⟨M₀,H₀,hM₀,hH₀,?_⟩
  intro F _ _ _ Y _ M N hM hN m Q P B tor ok good hn hu ht recv bad b d r S D R H hb cb hd cd hr cr a x height out
  obtain ⟨c,hc,cc,cur⟩ := curve F r R hr cr
  obtain ⟨p,hp,cp,par⟩ := param F (fun i => markedShort (g₂ i) (g₃ i))
  let exc := fun v => if v ∈ recv then Finset.univ else bad v
  have zero : ∀ s, coefficientCost (K:=F) s (fun _ => 0) (fun _ => 0) ≤ 0 := by
    intro s; simp [coefficientCost]
  have step := markedFiniteCombine a ok M N hM hN m (fun _ => rfl) recv exc ∅
    (fun _ => 0) b c p d 0 S _ H₀ D (fun _ => le_rfl) hb hc hp hd zero cb cc cp cd
    (by intro v hv y hy; simp [exc,hv] at hy)
  have rest : ∃ g : FinitePlace F → ℝ, (∀ v, 0 ≤ g v) ∧
      (∀ s, coefficientCost s g (fun _ => 0) ≤ 0+S+4*(log M₀+R)+H₀+66*D+15*log (M*N:ℕ)) ∧
      ∀ v y, y ∉ exc v → y ∉ (∅ : Finset Y) → ∀ i, v (x y i) ≤ exp (g v) := by
    apply step
    intro v hv y hy _ hyok
    obtain ⟨bb,hq,hplus,hminus,htr⟩ := out v hv y (by simpa [exc,hv] using hy) hyok
    refine ⟨bb,cur v (m y) N (Q y) P (B y) (tor y) (good y hyok) hn hu ht hq hplus hminus,?_⟩
    intro i j
    obtain ⟨h,h'⟩ := par i j _ (hu i j) (ht i j) v
    exact ⟨_,tor y i j,rfl,h,h',htr i j⟩
  obtain ⟨g,hg,cg,fin⟩ := rest
  rw [zero_add] at cg
  obtain ⟨A,Z,hA,hZ,nA,nZ,clear,ord⟩ := chosenLocalIdeals
    (fun y z => ∃ j, x y j = z) (fun v y => v ∉ recv ∧ y ∉ bad v) H _ g hg cg height
    (by rintro v y ⟨hv,hy⟩ _ ⟨j,rfl⟩; exact fin v y (by simpa [exc,hv] using hy) (by simp) j)
  exact ⟨A,Z,hA,hZ,nA,nZ,fun y j => clear y _ ⟨j,rfl⟩,fun v hv y hy => ord v y ⟨hv,hy⟩⟩
#print axioms psiManyPhysicalIdeals
end Q484.HeightFull
