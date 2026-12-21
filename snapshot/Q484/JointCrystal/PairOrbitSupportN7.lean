import Q484.JointCrystal.PairOrbitFeeN7

namespace Q484.JointCrystal
open Q484.Upper Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical

theorem pairOrbitSupportN7 {K Ξ X D : Type} [Field K] [Fintype X] [DecidableEq X]
    {m₂ k₁ s : ℕ} (Z Znew : Ξ → Matrix X X K) (ψ : K →+* ℂ)
    (encode : Fin s × Bool → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ)
    (extra : ℕ) (sites : Ξ → Finset D) (bad : Ξ → D → Finset X)
    (outside : ∀ t l, boundedLetter m₂ l → let j := encode t l
      ∀ x, (∀ a ∈ sites j, x ∉ bad j a) → ∀ y, Znew j x y = Z j x y)
    (budget : ∀ t l, boundedLetter m₂ l → let j := encode t l
      ((sites j).biUnion (bad j)).card ≤ extra) :
    ∀ t l, boundedLetter m₂ l → let j := encode t l
      ((Znew j).map ψ - (Z j).map ψ).rank ≤ extra := by
  intro t l hl
  let j := encode t l
  let S := (sites j).biUnion (bad j)
  let M := (Znew j).map ψ - (Z j).map ψ
  let P : Matrix X (↥S) ℂ := Matrix.of fun x i => if x = i.val then 1 else 0
  let Q : Matrix (↥S) X ℂ := Matrix.of fun i y => M i.val y
  have factor : M = P * Q := by
    ext x y
    rw [Matrix.mul_apply]
    by_cases hx : x ∈ S
    · rw [Finset.sum_eq_single (⟨x,hx⟩ : ↥S)]
      · simp [P,Q]
      · intro i _ hi
        have h : x ≠ i.val := fun e => hi (Subtype.ext e.symm)
        simp [P,h]
      · simp
    · have ho : ∀ a ∈ sites j, x ∉ bad j a :=
        fun a ha h => hx (Finset.mem_biUnion.mpr ⟨a,ha,h⟩)
      have hz : M x y = 0 := by
        have he : Znew j x y = Z j x y := outside t l hl x ho y
        simp [M,he]
      rw [hz]
      symm
      apply Finset.sum_eq_zero
      intro i _
      have h : x ≠ i.val := fun e => hx (e.symm ▸ i.property)
      simp [P,h]
  change M.rank ≤ extra
  rw [factor]
  refine (Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_card_width P |>.trans ?_)
  rw [Fintype.card_coe]
  exact budget t l hl

#print axioms pairOrbitSupportN7
end Q484.JointCrystal
