import Q484.Compression.DualGrid
namespace Q484.JointCrystal

theorem manyPairAtlasDim {A B I T G : Type} [Fintype A] [Fintype B] [Fintype I]
    [DecidableEq I] [Fintype T] [Fintype G] [Nonempty I] {n : ℕ}
    (hx : 0 < Fintype.card (A × ((T × (I → G)) × (I → B))))
    (hy : Fintype.card (A × ((T × (I → G)) × (I → B))) ≤ 2^(n/2))
    {D : ℝ} (hn : (n : ℝ) ≤ D) : (Fintype.card (B × G) : ℝ) ≤ (2 : ℝ)^D := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hx
  obtain ⟨i⟩ := ‹Nonempty I›
  let f : B × G → A × ((T × (I → G)) × (I → B)) :=
    fun y => (x.1, ((x.2.1.1, fun _ => y.2), fun _ => y.1))
  have hf : Function.Injective f := by
    intro y z he
    exact congrArg (fun v : A × ((T × (I → G)) × (I → B)) => (v.2.2 i,v.2.1.2 i)) he
  have hh := (Fintype.card_le_of_injective f hf).trans hy
  have hh' : (Fintype.card (B × G) : ℝ) ≤ (2 : ℝ)^(n/2 : ℕ) := by exact_mod_cast hh
  rw [← Real.rpow_natCast] at hh'
  exact hh'.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    ((Nat.cast_le.mpr (Nat.div_le_self n 2)).trans hn))

#print axioms manyPairAtlasDim

variable {d N : ℕ} [NeZero N] {K : Type} [Field K]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem manyPairAtlasChar (τ : K →+* ℂ) (ζ : K)
    (h₀ : τ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (χ : G → G →* Kˣ) (hχ : ∀ a b : G, (χ a b : K) = ζ ^ (∑ i, a.toAdd i * b.toAdd i).val) :
    Function.Injective χ := by
  intro a b hab
  apply Multiplicative.toAdd.injective
  funext i
  let t : G := Multiplicative.ofAdd (fun j => if j = i then 1 else 0)
  have he := congrArg (fun f : G →* Kˣ => τ (f t : K)) hab
  change τ (χ a t : K) = τ (χ b t : K) at he
  rw [hχ, hχ, map_pow, map_pow, h₀] at he
  simp [t] at he
  have hroot := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  exact ZMod.val_injective N (hroot.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) he)

#print axioms manyPairAtlasChar
end Q484.JointCrystal

