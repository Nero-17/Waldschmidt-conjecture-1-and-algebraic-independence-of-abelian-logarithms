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

end
end Q484.HeightGrid
