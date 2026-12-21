import Q484.HeightFull.MarkedPhysicalRow
import Q484.AddChange.Multiply

namespace Q484.HeightFull
open NumberField Q484.Local Q484.AddChange Q484.Height.MarkedProjection Real
open scoped Classical
set_option maxHeartbeats 1600000
variable {I F : Type} {K : I → Type} [Field F] [NumberField F]
    [Fintype I] [∀ i, Fintype (K i)]

theorem markedPhysicalUnits (a : Values (F:=F) K) (ok : Prop)
    (D : ℝ) (hD : 0 ≤ D)
    (units : ok → ∀ i j, jointEnvelope
      (fun z => a.Y i j = z ∨ (a.Y i j)⁻¹ = z) D) :
    ∃ (c : FinitePlace F → ℝ) (b : InfinitePlace F → ℝ),
    (∀ v, 0 ≤ c v) ∧ (∀ v, 0 ≤ b v) ∧
    (∀ s, coefficientCost s c b ≤ Fintype.card (Σ i, K i) * D) ∧
    (ok → ∀ (v : FinitePlace F) i j,
      log (max 1 (max (v (a.Y i j)) (v ((a.Y i j)⁻¹)))) ≤ c v) ∧
    (ok → ∀ (v : InfinitePlace F) i j,
      log (max 1 (max ‖v.embedding (a.Y i j)‖ ‖v.embedding ((a.Y i j)⁻¹)‖)) ≤ b v) := by
  by_cases h : ok
  · let fam : (Σ i, K i) → F → Prop := fun l z => a.Y l.1 l.2 = z ∨ (a.Y l.1 l.2)⁻¹ = z
    have hh (l : Σ i, K i) : jointEnvelope (fam l) D := units h l.1 l.2
    obtain ⟨c,b,hc,hb,fin,arch,cost⟩ := jointEnvelope_union hh Finset.univ
    refine ⟨c,b,hc,hb,by simpa using cost,?_,?_⟩
    · intro _ v i j
      apply (log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mpr
      exact max_le (one_le_exp_iff.mpr (hc v)) (max_le
        (fin v _ ⟨⟨i,j⟩,Finset.mem_univ _,.inl rfl⟩) (fin v _ ⟨⟨i,j⟩,Finset.mem_univ _,.inr rfl⟩))
    · intro _ v i j
      apply (log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mpr
      exact max_le (one_le_exp_iff.mpr (hb v)) (max_le
        (arch v _ ⟨⟨i,j⟩,Finset.mem_univ _,.inl rfl⟩) (arch v _ ⟨⟨i,j⟩,Finset.mem_univ _,.inr rfl⟩))
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => le_rfl, ?_,
      fun hh => (h hh).elim, fun hh => (h hh).elim⟩
    intro s
    simpa [coefficientCost] using (show 0 ≤ (Fintype.card (Σ i, K i) : ℝ)*D by positivity)

theorem markedPhysicalMultiply (x y : F) {C D : ℝ}
    (a : jointEnvelope (fun z => x = z ∨ x⁻¹ = z) C)
    (b : jointEnvelope (fun z => y = z ∨ y⁻¹ = z) D) :
    jointEnvelope (fun z => x*y = z ∨ (x*y)⁻¹ = z) (C+D) := by
  apply (jointEnvelope_multiply a b 1).mono _ (by simp)
  rintro z (rfl|rfl)
  · exact .inr ⟨x,y,1,.inl rfl,.inl rfl,le_rfl,by rw [pow_one]⟩
  · exact .inr ⟨x⁻¹,y⁻¹,1,.inr rfl,.inr rfl,le_rfl,by rw [pow_one,mul_inv]⟩

#print axioms markedPhysicalUnits
#print axioms markedPhysicalMultiply
end Q484.HeightFull
