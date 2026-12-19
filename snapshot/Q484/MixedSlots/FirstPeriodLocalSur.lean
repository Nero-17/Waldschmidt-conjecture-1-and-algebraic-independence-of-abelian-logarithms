import Q484.Height.VectorTorsion

namespace Q484.MixedSlots
open Q484.Height

theorem firstPeriodLocalSur {D : Type*} [AddCommGroup D] (n : ℕ) (hn : 0 < n)
    (count : Nat.card (killedBy n D) = n ^ 2)
    (countSq : Nat.card (killedBy (n ^ 2) D) = (n ^ 2) ^ 2) :
    ∀ y : D, n • y = 0 → ∃ x : D, n • x = y := by
  classical
  letI : Finite (killedBy n D) := Nat.finite_of_card_ne_zero (by rw [count]; positivity)
  letI : Finite (killedBy (n ^ 2) D) :=
    Nat.finite_of_card_ne_zero (by rw [countSq]; positivity)
  letI := Fintype.ofFinite (killedBy n D)
  letI := Fintype.ofFinite (killedBy (n ^ 2) D)
  let s : D → D := fun y => if h : ∃ z : D, n • z = y then h.choose else 0
  have hs (x : D) : n • s (n • x) = n • x := by
    have h : ∃ z : D, n • z = n • x := ⟨x,rfl⟩
    unfold s
    rw [dif_pos h]
    exact h.choose_spec
  let f : killedBy (n ^ 2) D → killedBy n D × killedBy n D := fun x =>
    (⟨n • x.val, by
       change n • (n • x.val) = 0
       rw [← mul_smul, ← pow_two]
       exact x.property⟩,
     ⟨x.val - s (n • x.val), by
       change n • (x.val - s (n • x.val)) = 0
       rw [smul_sub,hs,sub_self]⟩)
  have inj : Function.Injective f := by
    intro x y h
    have h₁ : n • x.val = n • y.val :=
      congrArg (fun p : killedBy n D × killedBy n D => p.1.val) h
    have h₂ : x.val - s (n • x.val) = y.val - s (n • y.val) :=
      congrArg (fun p : killedBy n D × killedBy n D => p.2.val) h
    rw [h₁] at h₂
    apply Subtype.ext
    simpa only [sub_add_cancel] using congrArg (fun z : D => z + s (n • y.val)) h₂
  have eq : Fintype.card (killedBy (n ^ 2) D) =
      Fintype.card (killedBy n D × killedBy n D) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod,
      countSq, count, ← pow_two]
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,eq⟩
  intro y hy
  obtain ⟨x,hx⟩ := bij.2 (⟨y,hy⟩,0)
  exact ⟨x.val,congrArg (fun p : killedBy n D × killedBy n D => p.1.val) hx⟩

#print axioms firstPeriodLocalSur
end Q484.MixedSlots
