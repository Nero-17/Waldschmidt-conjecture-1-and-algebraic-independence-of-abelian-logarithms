import JUseStationMask
namespace Q484.Tensor
open Module
variable {K E D ι κ : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

theorem stationRowsMask_deleted_rank_le
    (tensor : E →ₗ[K] (D → K)) (rowsA : ι → D) (rowsB : κ → D) (bad : Finset D)
    (hcover : ∀ d, d ∉ Set.range rowsA → d ∉ Set.range rowsB → d ∈ bad) :
    finrank K (LinearMap.range tensor) ≤
      finrank K (LinearMap.range ((stationRowsMask rowsA rowsB).comp tensor)) + bad.card := by
  classical
  let retained : E →ₗ[K] (D → K) := (stationRowsMask rowsA rowsB).comp tensor
  let deleted : E →ₗ[K] (↥bad → K) := LinearMap.pi (fun d : ↥bad =>
    (LinearMap.proj (d : D) : (D → K) →ₗ[K] K).comp tensor)
  let both : E →ₗ[K] (LinearMap.range retained × (↥bad → K)) :=
    retained.rangeRestrict.prod deleted
  have hker : LinearMap.ker both = LinearMap.ker tensor := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro hx
      have hr : retained x = 0 := congrArg Subtype.val (congrArg Prod.fst hx)
      have hd : deleted x = 0 := congrArg Prod.snd hx
      funext d
      change tensor x d = 0
      by_cases h : d ∈ Set.range rowsA ∨ d ∈ Set.range rowsB
      · have he : retained x d = tensor x d := by
          change (if d ∈ Set.range rowsA ∨ d ∈ Set.range rowsB then tensor x d else 0) = _
          exact if_pos h
        exact he.symm.trans (congrFun hr d)
      · have hbad := hcover d (fun ha => h (Or.inl ha)) (fun hb => h (Or.inr hb))
        exact congrFun hd ⟨d,hbad⟩
    · intro hx
      apply Prod.ext
      · apply Subtype.ext
        change stationRowsMask rowsA rowsB (tensor x) = 0
        rw [hx, map_zero]
      · funext d
        exact congrFun hx (d : D)
  have hrank : finrank K (LinearMap.range tensor) = finrank K (LinearMap.range both) := by
    have h := both.finrank_range_add_finrank_ker
    rw [hker] at h
    exact Nat.add_right_cancel (tensor.finrank_range_add_finrank_ker.trans h.symm)
  rw [hrank]
  calc
    _ ≤ finrank K (LinearMap.range retained × (↥bad → K)) := Submodule.finrank_le _
    _ = finrank K (LinearMap.range retained) + bad.card := by
      rw [Module.finrank_prod, Module.finrank_pi]
      simp

theorem stationRowsMask_deleted_rank_loss
    (tensor : E →ₗ[K] (D → K)) (rowsA : ι → D) (rowsB : κ → D) (bad : Finset D)
    (hcover : ∀ d, d ∉ Set.range rowsA → d ∉ Set.range rowsB → d ∈ bad)
    (s : Set E) (ha : ∀ x ∈ s, ∀ i, tensor x (rowsA i) = 0)
    (hb : ∀ x ∈ s, ∀ j, tensor x (rowsB j) = 0) :
    finrank K (LinearMap.range tensor) + finrank K (Submodule.span K s) ≤
      finrank K E + bad.card := by
  have h₁ := stationRowsMask_deleted_rank_le tensor rowsA rowsB bad hcover
  have h₂ := stationRowsMask_rank_loss tensor rowsA rowsB s ha hb
  omega
end Q484.Tensor
