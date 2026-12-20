import Q484.Local.ReceivingCost
import Q484.Local.PlaceIndex
namespace Q484.HeightFull
open NumberField IsDedekindDomain Q484.Division Q484.Local
open scoped Classical
theorem markedReceivingCost {L F Cp Y I : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    [Algebra L F] [NormedField Cp] (q : ℕ) [Fact q.Prime]
    (place : Ideal (𝓞 L)) [place.IsMaximal] [place.LiesOver (Ideal.span {(q : ℤ)})]
    (embedP : ↥(primesOverFinset place (𝓞 F)) → (F →+* Cp))
    (hs : ∀ v z, ‖embedP v z‖ = ‖algebraMap F (receiveField F q place v) z‖)
    (x : Y → I → F) (badF : FinitePlace F → Finset Y) (pure : Finset Y)
    {recvH : ℝ} (hrecvH : 0 ≤ recvH)
    (hrx : ∀ v y, y ∉ badF (placeIndex F place v) → y ∉ pure → ∀ i, ‖embedP v (x y i)‖ ≤ Real.exp recvH) :
    ∃ g : FinitePlace F → ℝ, (∀ v, 0 ≤ g v) ∧ (∀ s, coefficientCost s g (fun _ => 0) ≤ recvH) ∧
      ∀ v ∈ receivingPlaces F place, ∀ y, y ∉ badF v → y ∉ pure → ∀ i, v (x y i) ≤ Real.exp (g v) := by
  refine ⟨receivingCost q recvH,receivingCost_nonneg q hrecvH,?_,?_⟩
  · intro s
    simpa [coefficientCost] using receivingCost_sum q hrecvH s
  intro w hw
  obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hw
  intro y hy hp i
  have h := hrx v y hy hp i
  rw [hs] at h
  have hd : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < Module.finrank ℚ F from Module.finrank_pos).ne'
  have hc := (receive_scale_le F q place v (x y i) (Real.exp recvH) (Real.exp_pos _).le).mpr h
  refine hc.trans_eq ?_
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  apply congrArg Real.exp
  unfold ballWeight receivingCost
  rw [div_right_comm, div_mul_cancel₀ _ hd, mul_comm]
  <;> rfl
#print axioms markedReceivingCost
end Q484.HeightFull
