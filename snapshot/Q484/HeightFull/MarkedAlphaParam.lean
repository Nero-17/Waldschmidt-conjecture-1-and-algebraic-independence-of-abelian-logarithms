import Q484.HeightFull.ChartArgument
import Q484.Signed.CMBaseClosure

namespace Q484.HeightGrid
open Q484.Signed Q484.Crystal
noncomputable section
variable {I J K V : Type} [Field K]

theorem exists_chartArgument (row col : J → I) (n₀ : ℕ) (hn : (n₀ : K) ≠ 0)
    (idx : V → Option (MarkIndex I J)) (Γ : V → K)
    (hz : ∀ i, idx i = none → Γ i = 0)
    (hf : ∀ i j, idx i = idx j → Γ i = Γ j) :
    ∃ x, Γ = chartArgument row col n₀ x ∘ idx := by
  classical
  let y : MarkIndex I J → K := fun z =>
    if h : ∃ i, idx i = some z then Γ h.choose / (n₀ : K) else 0
  let x : MarkParam I J → K := Sum.elim
    (Sum.elim (fun z => y (.inl z)) (fun j => y (.inr j) +
      y (.inl (col j,0)) * y (.inl (row j,1)))) (fun _ => 0)
  have hx (z : MarkIndex I J) : chartArgument row col n₀ x (some z) = (n₀ : K) * y z := by
    cases z <;> simp [chartArgument,x]
  refine ⟨x,?_⟩
  funext i
  simp only [Function.comp_apply]
  cases hi : idx i with
  | none => exact hz i hi
  | some z =>
    have h : ∃ j, idx j = some z := ⟨i,hi⟩
    rw [hx,show y z = Γ h.choose / (n₀ : K) from dif_pos h,
      mul_div_cancel₀ _ hn]
    exact hf i h.choose (hi.trans h.choose_spec.symm)

def markedAlphaIndex : I ⊕ J → Option (MarkIndex I J)
  | .inl i => some (.inl (i,0))
  | .inr j => some (.inr j)

theorem markedAlphaParam {Base Cp : Type} [Field Base] [NumberField Base]
    [NontriviallyNormedField Cp] [CharZero Cp] (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] Cp] (σ : Base →ₐ[ℚ] Cp)
    (point₀ : I ⊕ J → Cp) (mem : ∀ i, point₀ i ∈ closure (Set.range σ))
    (row col : J → I) (n₀ : ℕ) (hn : n₀ ≠ 0) :
    ∃ x : MarkParam I J → cmBaseClosure p σ,
      (fun i => (⟨point₀ i,mem i⟩ : cmBaseClosure p σ)) =
        chartArgument row col n₀ x ∘ markedAlphaIndex := by
  apply exists_chartArgument row col n₀ (by exact_mod_cast hn)
  · rintro (i|j) h <;> cases h
  · rintro (i|j) (k|l) h <;> simp [markedAlphaIndex] at h <;> subst_vars <;> rfl

#print axioms exists_chartArgument
#print axioms markedAlphaParam

end
end Q484.HeightGrid
