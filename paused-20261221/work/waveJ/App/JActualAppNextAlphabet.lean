import RationalAlphabetU30
namespace Q484.Perimeter.Scalar
open Q484.Spectral (cartesianLength)
open Q484.Tensor (δ)
open scoped Classical
noncomputable section

theorem dyadic_supported_alphabet_U30 {Δ : Set (ℝ × ℝ) → ℝ}
    (G : WholePlane ℚ Δ) (bits : G.bits)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b)
    (S : Type) [Fintype S] [DecidableEq S] (p : S → ℝ × ℝ)
    (hp : Function.Injective p) (ap : 0 < Δ (Set.range p))
    (I : Set S) (hi : I.Nonempty) (n : ℕ) :
    Δ (Set.range p) * (Real.log ((G.atSites S p hp ap).value
      (fun i => i ∈ I → Fin (2 ^ n)) (fullDiagonal I (Fin (2 ^ n)))) / Real.log 2) =
        δ (p '' I) * (n : ℝ) := by
  letI : Nonempty (Fin (2 ^ n)) := ⟨⟨0, by positivity⟩⟩
  have hlog : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [rational_supported_alphabet_U30 G bits pos pair S p hp ap I hi (Fin (2 ^ n))]
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    mul_div_cancel_right₀ _ hlog]

theorem finite_pair_witness_U30 {Δ : Set (ℝ × ℝ) → ℝ}
    (G : WholePlane ℚ Δ) (bits : G.bits)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b)
    (t : Set (ℝ × ℝ)) (ht : t.Finite) (hn : t.Nontrivial) :
    0 < δ t ∧ ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ δ {a,b} = cartesianLength a b ∧
      0 < cartesianLength a b := by
  have he := rational_perimeter G (G.diagonals_of_bits bits) pos pair
  refine ⟨(pos t ht hn).trans_eq (he t ht hn.nonempty), ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hn
  have hf : ({a,b} : Set (ℝ × ℝ)).Finite := (Set.finite_singleton b).insert a
  have hnt : ({a,b} : Set (ℝ × ℝ)).Nontrivial := ⟨a, by simp, b, by simp, hab⟩
  exact ⟨a, ha, b, hb, hab, (he _ hf hnt.nonempty).symm.trans (pair a b),
    (pos _ hf hnt).trans_eq (pair a b)⟩

end
end Q484.Perimeter.Scalar
