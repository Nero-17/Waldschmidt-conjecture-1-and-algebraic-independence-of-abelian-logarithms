import Q484.HeightFull.ChosenGeneratorEnvelope
import Q484.SignedFull.DirectPsiChart
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection Q484.FourierCut
open Q484.Smooth Q484.Local NumberField Q484.Signed.Direct
noncomputable section
open scoped Classical NumberField
set_option maxHeartbeats 2000000
variable {I F : Type} [LinearOrder I] [Field F]
    {B₀ : PsiAxis I → Type} [∀ i, AddCommGroup (B₀ i)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {d N : ℕ} [NeZero N] (e : Fin d ≃ Col I (PairIndex I))
    (β : ∀ i, killedBy N (B₀ i) ≃+ ZMod N × ZMod N) (coord : ∀ i, B₀ i → Fin 3 → F)
    (root : ZMod N → F)
local notation "G" => Multiplicative (Fin d → ZMod N)

def chosenManyGeneratorBase (w : Col I (PairIndex I) → ZMod N) (i : PsiAxis I) : B₀ i :=
  chosenGeneratorBase (β i) w i

theorem chosenManyGeneratorKilled (w : Col I (PairIndex I) → ZMod N) (i : PsiAxis I) :
    N • chosenManyGeneratorBase β w i = 0 :=
  chosenGeneratorKilled (β i) w i
def chosenManyGeneratorPoint (y : G) : ChosenGenerator I (PairIndex I) → F :=
  let w := y.toAdd ∘ e.symm
  let t := (columnSplit I N w).1
  fun j => match j with
  | .inl _ => (t.1.val : F) / N
  | .inr (.inl (i,r)) => coord i (chosenManyGeneratorBase β w i) r
  | .inr (.inr (j,b)) => if b then root (t.2.2 j) else (root (t.2.2 j))⁻¹

theorem chosenManyGeneratorPoint_map (σ : F →+* ℂ) (y : G) :
    σ ∘ chosenManyGeneratorPoint e β coord root y =
      chosenManyGeneratorPoint e β (fun i x r => σ (coord i x r)) (σ ∘ root) y := by
  funext j
  rcases j with _ | (⟨i,r⟩|⟨j,b⟩)
  · simp only [Function.comp_apply, chosenManyGeneratorPoint, map_div₀, map_natCast]
  · rfl
  · cases b <;> simp [chosenManyGeneratorPoint]

def chosenManyGeneratorAxis : ChosenGenerator I (PairIndex I) → PsiAxis I
  | .inr (.inl (i,_)) => i
  | _ => .inr (.inl 0)

theorem chosenManyGeneratorPoint_eq (y : G) (j : ChosenGenerator I (PairIndex I)) :
    chosenManyGeneratorPoint e β coord root y j =
    chosenGeneratorPoint e (β (chosenManyGeneratorAxis j)) (coord (chosenManyGeneratorAxis j)) root y j := by
  rcases j with _ | (⟨i,r⟩|⟨j,b⟩) <;> rfl

variable [NumberField F]

theorem chosenManyGeneratorIntegral (hroot : ∀ t, root t ^ N = 1)
    (hc : ∀ i (P : B₀ i), N • P = 0 → ∀ r, IsIntegral ℤ (((12*N^4:ℕ):F)*coord i P r))
    (y : G) (j : ChosenGenerator I (PairIndex I)) :
    IsIntegral ℤ (((12*N^4:ℕ):F)*chosenManyGeneratorPoint e β coord root y j) := by
  rw [chosenManyGeneratorPoint_eq]
  exact chosenGeneratorIntegral e _ _ root hroot (hc (chosenManyGeneratorAxis j)) y j

theorem chosenManyGeneratorArch (hroot : ∀ t, root t ^ N = 1)
    (σ : F →+* ℂ) {A : ℝ} (ha : 1 ≤ A)
    (hc : ∀ i (P : B₀ i), N • P = 0 → ∀ r, ‖σ (coord i P r)‖ ≤ A)
    (y : G) (j : ChosenGenerator I (PairIndex I)) :
    ‖σ (chosenManyGeneratorPoint e β coord root y j)‖ ≤ A := by
  rw [chosenManyGeneratorPoint_eq]
  exact chosenGeneratorArch e _ _ root hroot σ ha (hc (chosenManyGeneratorAxis j)) y j

#print axioms chosenManyGeneratorPoint_map
#print axioms chosenManyGeneratorIntegral
#print axioms chosenManyGeneratorArch
variable (hroot : ∀ t, root t ^ N = 1)
    (hc : ∀ i (P : B₀ i), N • P = 0 → ∀ r, IsIntegral ℤ (((12*N^4:ℕ):F)*coord i P r))

include hroot hc in
theorem chosenManyGeneratorEnvelope {A : ℝ} (ha : 1 ≤ A)
    (harch : ∀ (σ : F →+* ℂ) i (P : B₀ i), N • P = 0 → ∀ r, ‖σ (coord i P r)‖ ≤ A) :
    let point := chosenManyGeneratorPoint e β coord root
    (∀ y, jointEnvelope (K:=F) (fun z => ∃ i, point y i = z)
      (Real.log ((12*N^4:ℕ):ℝ) + Real.log A)) ∧
    ∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ s, coefficientCost s f (fun _ => 0) ≤ Real.log ((12*N^4:ℕ):ℝ)) ∧
      ∀ (v : FinitePlace F) y i, v (point y i) ≤ Real.exp (f v) := by
  intro point
  have hn : 0 < N := NeZero.pos N
  have hd : 0 < 12*N^4 := by positivity
  let D : Ideal (𝓞 F) := Ideal.span {((12*N^4:ℕ):𝓞 F)}
  have hD : D ≠ ⊥ := natCast_span_ne_bot hd
  have clear (y : G) (i) : IdealClears D (point y i) :=
    idealClears_natCast (chosenManyGeneratorIntegral e β coord root hroot hc y i)
  constructor
  · intro y
    rw [← max_eq_right ha]
    apply principal_joint_envelope _ _ hd.ne' A
    · rintro _ ⟨i,rfl⟩
      exact clear y i
    · rintro _ ⟨i,rfl⟩ σ
      exact chosenManyGeneratorArch e β coord root hroot σ ha (harch σ) y i
  obtain ⟨f,hf,hfin,hcost⟩ := registerFiniteCost D hD (fun _ => 0)
  refine ⟨f,hf,?_,fun v y i => hfin v D (fun _ => id) _ (clear y i)⟩
  intro s
  exact (hcost s).trans (by unfold D; rw [normalizedLogNorm_natCast]; simp [coefficientCost])

include hroot hc in
theorem chosenManyGeneratorReceive {L : Type} [NormedField L] [IsUltrametricDist L]
    (σ : F →+* L) (y : G) (i : ChosenGenerator I (PairIndex I)) :
    ‖σ (chosenManyGeneratorPoint e β coord root y i)‖ ≤ ‖((12*N^4:ℕ):L)‖⁻¹ := by
  have hn : 0 < N := NeZero.pos N
  have hd : 0 < 12*N^4 := by positivity
  have hz : ((12*N^4:ℕ):L) ≠ 0 := by
    rw [← map_natCast σ]
    exact (map_ne_zero σ).mpr (Nat.cast_ne_zero.mpr hd.ne')
  have h := Q484.Division.integral_norm_le_one σ
    (⟨_,chosenManyGeneratorIntegral e β coord root hroot hc y i⟩ : 𝓞 F)
  change ‖σ (((12*N^4:ℕ):F)*chosenManyGeneratorPoint e β coord root y i)‖ ≤ 1 at h
  rw [map_mul, map_natCast, norm_mul] at h
  rw [← one_div, le_div_iff₀ (norm_pos_iff.mpr hz),mul_comm]
  exact h

#print axioms chosenManyGeneratorEnvelope
#print axioms chosenManyGeneratorReceive
end
end Q484.HeightGrid

