import JActualTower1652Primitive
namespace Q484.Curve
open Module

theorem tower1728Points {L E G : Type*} [Field L] [AddCommGroup E] [Module L E]
    [FiniteDimensional L E] [AddCommGroup G] (H : AddSubgroup G) (logMap : G →+ E)
    {J : Type*} [Fintype J] (B : J → Type*) [∀ j, Fintype (B j)] (r a : J → ℕ)
    (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (dual : ∀ j, Fin (r j) → (Fin (a j) → L) →ₗ[L] L)
    (paired : ∀ j k l, dual j k (M j l) = if l = k then 1 else 0)
    (points : ∀ j, B j → Fin (r j) → H)
    (same : ∀ j b k, R j b (logMap (points j b k).val) = M j k)
    (other : ∀ j b j' b' k, (Sigma.mk j b : Σ i, B i) ≠ ⟨j',b'⟩ →
      R j b (logMap (points j' b' k).val) = 0) :
    (∑ j, Fintype.card (B j) * r j) ≤
      finrank L (Submodule.span L (logMap '' (H : Set G))) := by
  classical
  let v := fun i : Σ j, B j × Fin (r j) => logMap (points i.1 i.2.1 i.2.2).val
  have li : LinearIndependent L v := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw i
    rcases i with ⟨j,b,k⟩
    let f := (dual j k).comp (R j b)
    have he : ∀ i : Σ j, B j × Fin (r j), f (v i) =
        if i = ⟨j,b,k⟩ then 1 else 0 := by
      rintro ⟨j',b',l⟩
      by_cases h : (Sigma.mk j b : Σ i, B i) = ⟨j',b'⟩
      · cases h
        simp [f,v,same,paired]
      · have ne : (Sigma.mk j' (b',l) : Σ i, B i × Fin (r i)) ≠ ⟨j,b,k⟩ := by
          intro e
          exact h (congrArg (fun i : Σ j, B j × Fin (r j) => Sigma.mk i.1 i.2.1) e.symm)
        simp [f,v,other j b j' b' l h,ne]
    have hz := congrArg f hw
    rw [map_sum,map_zero] at hz
    simpa [map_smul,he] using hz
  have le : Submodule.span L (Set.range v) ≤ Submodule.span L (logMap '' (H : Set G)) := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨_,(points i.1 i.2.1 i.2.2).property,rfl⟩
  simpa only [finrank_span_eq_card li,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
    using Submodule.finrank_mono le

#print axioms tower1728Points
end Q484.Curve
