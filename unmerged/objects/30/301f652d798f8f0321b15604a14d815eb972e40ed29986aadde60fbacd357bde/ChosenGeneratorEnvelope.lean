import Q484.HeightFull.ChosenGeneratorHeight
import Q484.Division.IntegralNorm
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection Q484.FourierCut
open Q484.Smooth Q484.Local NumberField
noncomputable section
open scoped Classical NumberField
set_option maxHeartbeats 2000000
variable {I B F : Type} [LinearOrder I] [AddCommGroup B] [Field F] [NumberField F]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {d N : ℕ} [NeZero N] (e : Fin d ≃ Col I (PairIndex I))
    (β : killedBy N B ≃+ ZMod N × ZMod N) (coord : B → Fin 3 → F)
    (root : ZMod N → F)
local notation "G" => Multiplicative (Fin d → ZMod N)


variable (hroot : ∀ t, root t ^ N = 1)
    (hc : ∀ P, N • P = 0 → ∀ r, IsIntegral ℤ (((12*N^4:ℕ):F)*coord P r))

include hroot hc in
theorem chosenGeneratorEnvelope {A : ℝ} (ha : 1 ≤ A)
    (harch : ∀ (σ : F →+* ℂ) P, N • P = 0 → ∀ r, ‖σ (coord P r)‖ ≤ A) :
    let point := chosenGeneratorPoint e β coord root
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
    idealClears_natCast (chosenGeneratorIntegral e β coord root hroot hc y i)
  constructor
  · intro y
    rw [← max_eq_right ha]
    apply principal_joint_envelope _ _ hd.ne' A
    · rintro _ ⟨i,rfl⟩
      exact clear y i
    · rintro _ ⟨i,rfl⟩ σ
      exact chosenGeneratorArch e β coord root hroot σ ha (harch σ) y i
  obtain ⟨f,hf,hfin,hcost⟩ := registerFiniteCost D hD (fun _ => 0)
  refine ⟨f,hf,?_,fun v y i => hfin v D (fun _ => id) _ (clear y i)⟩
  intro s
  exact (hcost s).trans (by unfold D; rw [normalizedLogNorm_natCast]; simp [coefficientCost])

include hroot hc in
theorem chosenGeneratorReceive {L : Type} [NormedField L] [IsUltrametricDist L]
    (σ : F →+* L) (y : G) (i : ChosenGenerator I (PairIndex I)) :
    ‖σ (chosenGeneratorPoint e β coord root y i)‖ ≤ ‖((12*N^4:ℕ):L)‖⁻¹ := by
  have hn : 0 < N := NeZero.pos N
  have hd : 0 < 12*N^4 := by positivity
  have hz : ((12*N^4:ℕ):L) ≠ 0 := by
    rw [← map_natCast σ]
    exact (map_ne_zero σ).mpr (Nat.cast_ne_zero.mpr hd.ne')
  have h := Q484.Division.integral_norm_le_one σ
    (⟨_,chosenGeneratorIntegral e β coord root hroot hc y i⟩ : 𝓞 F)
  change ‖σ (((12*N^4:ℕ):F)*chosenGeneratorPoint e β coord root y i)‖ ≤ 1 at h
  rw [map_mul, map_natCast, norm_mul] at h
  rw [← one_div, le_div_iff₀ (norm_pos_iff.mpr hz),mul_comm]
  exact h

#print axioms chosenGeneratorEnvelope
#print axioms chosenGeneratorReceive
end
end Q484.HeightGrid
