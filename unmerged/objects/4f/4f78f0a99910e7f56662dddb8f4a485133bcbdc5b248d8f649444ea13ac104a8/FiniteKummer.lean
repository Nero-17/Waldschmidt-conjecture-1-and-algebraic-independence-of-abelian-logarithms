import Q484.HeightFull.OpenImage

namespace Q484.Height
open WeierstrassCurve.Affine
noncomputable section

private theorem combine_torsion {A : Type} [AddCommGroup A] {m n : ℕ}
    (h : m.Coprime n) (x y : A) (hx : m • x = 0) (hy : n • y = 0) :
    ∃ z : A, n • z = x ∧ m • z = y := by
  have hb : (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, h.gcd_eq_one, Nat.cast_one]
  refine ⟨m.gcdB n • x + m.gcdA n • y, ?_, ?_⟩
  · have e := congrArg (fun a : ℤ => a • x) hb
    simp only [add_smul, mul_comm (m : ℤ), mul_smul, Int.natCast_zsmul, hx, smul_zero,
      zero_add, one_smul] at e
    rw [smul_add, smul_comm n (m.gcdA n), hy, smul_zero, add_zero]
    exact e
  · have e := congrArg (fun a : ℤ => a • y) hb
    simp only [add_smul, mul_comm (n : ℤ), mul_smul, Int.natCast_zsmul, hy, smul_zero,
      add_zero, one_smul] at e
    rw [smul_add, smul_comm m (m.gcdB n), hx, smul_zero, zero_add]
    exact e

private theorem combine_levels {A I : Type} [AddCommGroup A] (x : adelicTate I A)
    (n : ℕ) (s : Finset Nat.Primes) (i : I) :
    ∃ z : A, (∏ l ∈ s, l.val ^ (n+1)) • z = 0 ∧
      ∀ l ∈ s, ∃ b : ℕ, (∏ r ∈ s, r.val ^ (n+1)) = b * l.val ^ (n+1) ∧
        b • z = x.val l n i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, smul_zero _, by simp⟩
  | @insert p s hp ih =>
    obtain ⟨y,hy,hys⟩ := ih
    have h : (p.val ^ (n+1)).Coprime (∏ r ∈ s, r.val ^ (n+1)) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro l hl
      exact (((Nat.coprime_primes p.property l.property).mpr
        (fun e => hp ((Subtype.ext e : p = l).symm ▸ hl))).pow_left _).pow_right _
    obtain ⟨z,hz,hz'⟩ := combine_torsion h _ _ (adelicTate_killed x p n i) hy
    rw [Finset.prod_insert hp]
    refine ⟨z, by rw [mul_smul,hz,adelicTate_killed], ?_⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact ⟨_, mul_comm _ _, hz⟩
    obtain ⟨b,hb,he⟩ := hys l hl
    exact ⟨b * p.val ^ (n+1), by rw [hb]; ring, by rw [mul_smul,hz',he]⟩

end
end Q484.Height
