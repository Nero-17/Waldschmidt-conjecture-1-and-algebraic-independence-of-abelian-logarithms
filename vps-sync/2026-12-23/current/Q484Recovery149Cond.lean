import Q484.Curve.IntegralRows
namespace Q484.Curve
open Module

theorem recovery149Lower {L E G : Type*} [Field L] [AddCommGroup E] [Module L E]
    [FiniteDimensional L E] [AddCommGroup G] (H : AddSubgroup G) (logMap : G →+ E)
    {J : Type*} [Fintype J] (B : J → Type*) [∀ j, Fintype (B j)] (r a : J → ℕ)
    (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (rows : ∀ j, LinearIndependent L (fun k => M j k))
    (points : ∀ j, B j → Fin (r j) → H)
    (same : ∀ j b k, R j b (logMap (points j b k).val) = M j k)
    (other : ∀ j b j' b' k, (Sigma.mk j b : Σ i, B i) ≠ ⟨j',b'⟩ →
      R j b (logMap (points j' b' k).val) = 0) :
    let v := fun i : Σ j, B j × Fin (r j) => logMap (points i.1 i.2.1 i.2.2).val
    LinearIndependent L v ∧ (∑ j, Fintype.card (B j) * r j) ≤
      finrank L (Submodule.span L (logMap '' (H : Set G))) := by
  classical
  intro v
  have li : LinearIndependent L v := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw i
    rcases i with ⟨j,b,k⟩
    have hz := congrArg (R j b) hw
    rw [map_sum,map_zero,Fintype.sum_sigma] at hz
    rw [Finset.sum_eq_single j] at hz
    · rw [Fintype.sum_prod_type,Finset.sum_eq_single b] at hz
      · simp only [map_smul,v,same] at hz
        exact Fintype.linearIndependent_iff.mp (rows j) (fun l => w ⟨j,b,l⟩) hz k
      · intro b' _ hne
        apply Finset.sum_eq_zero
        intro l _
        have ne : (Sigma.mk j b : Σ i, B i) ≠ ⟨j,b'⟩ := by simpa using hne.symm
        simp only [v,map_smul,other j b j b' l ne,smul_zero]
      · simp
    · intro j' _ hne
      apply Finset.sum_eq_zero
      rintro ⟨b',l⟩ _
      have ne : (Sigma.mk j b : Σ i, B i) ≠ ⟨j',b'⟩ :=
        fun h => hne (congrArg Sigma.fst h.symm)
      simp only [v,map_smul,other j b j' b' l ne,smul_zero]
    · simp
  refine ⟨li,?_⟩
  have le : Submodule.span L (Set.range v) ≤ Submodule.span L (logMap '' (H : Set G)) := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨_,(points i.1 i.2.1 i.2.2).property,rfl⟩
  simpa only [finrank_span_eq_card li,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
    using Submodule.finrank_mono le

#print axioms recovery149Lower
end Q484.Curve
