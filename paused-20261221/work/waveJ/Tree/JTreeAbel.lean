import AbelThreshold

namespace Q484.Curve

variable {A X Y V K : Type*} [AddCommGroup A] [AddCommGroup Y]
  [AddCommGroup V] [Field K] [Module K V] [CharZero K]

theorem abel_torsion_from_division {p : ℕ} (hp : 0 < p)
    (divide : ∀ y : Y, ∃ z : Y, p • z = y)
    (branch : ∃ y : Y, y ≠ 0 ∧ p • y = 0) :
    {y : Y | ∃ n : ℕ, 0 < n ∧ n • y = 0}.Infinite := by
  let T := {y : Y | ∃ n : ℕ, 0 < n ∧ n • y = 0}
  intro finite
  letI : Fintype T := finite.fintype
  let mul : T → T := fun y => ⟨p • y.val, by
    obtain ⟨n, hn, h⟩ := y.property
    exact ⟨n, hn, by rw [smul_comm, h, smul_zero]⟩⟩
  have onto : Function.Surjective mul := by
    intro y
    obtain ⟨z, hz⟩ := divide y.val
    obtain ⟨n, hn, h⟩ := y.property
    exact ⟨⟨z, n * p, Nat.mul_pos hn hp, by rw [mul_smul, hz, h]⟩,
      Subtype.ext hz⟩
  obtain ⟨y, hy, h⟩ := branch
  have inj := (Finite.injective_iff_surjective (f := mul)).mpr onto
  apply hy
  have eq : (⟨y, p, hp, h⟩ : T) = (⟨0, 1, Nat.zero_lt_one, by simp⟩ : T) := by
    apply inj
    apply Subtype.ext
    change p • y = p • (0 : Y)
    rw [h, smul_zero]
  exact congrArg Subtype.val eq

theorem abel_curve_division (Γ : AddSubgroup A) (f : X → A)
    (q : A →+ Y) (onto : Function.Surjective q) (L : A →+ V)
    (kernel : ∀ a, q a = 0 → a ∈ logPreimage Γ L K)
    (o : X) {g : ℕ}
    (abel : Function.Surjective (fun D : Fin g → X => ∑ i, (f (D i) - f o)))
    (curve : (∀ x, q (f x) = q (f o)) ∨ Function.Surjective (q ∘ f))
    {p : ℕ} (hp : 0 < p) (divide : ∀ a : A, ∃ b : A, p • b = a)
    (branch : ∃ y : Y, y ≠ 0 ∧ p • y = 0) :
    Function.Surjective (q ∘ f) ∧ (commonZeros Γ f L K).Infinite := by
  obtain ⟨y, hy, h⟩ := branch
  letI : Nontrivial Y := ⟨⟨y, 0, hy⟩⟩
  apply abel_curve_quotient Γ f q onto L kernel o abel curve
  refine abel_torsion_from_division hp ?_ ⟨y, hy, h⟩
  intro z
  obtain ⟨a, rfl⟩ := onto z
  obtain ⟨b, hb⟩ := divide a
  exact ⟨q b, by rw [← map_nsmul, hb]⟩

end Q484.Curve
