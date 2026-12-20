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
    simp only [add_smul, mul_comm (m : ℤ), mul_smul, natCast_zsmul, hx, smul_zero,
      zero_add, one_smul] at e
    rw [smul_add, smul_comm n (m.gcdA n), hy, smul_zero, add_zero]
    exact e
  · have e := congrArg (fun a : ℤ => a • y) hb
    simp only [add_smul, mul_comm (n : ℤ), mul_smul, natCast_zsmul, hy, smul_zero,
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

variable {K I : Type} [Field K] (W : WeierstrassCurve.Affine K)
    (L : Type) [Field L] [Algebra K L] [DecidableEq L] [DecidableEq K]
    (P : I → W.Point) (q : Nat.Primes → ℕ → I → Point (W.baseChange L))
    (hq : ∀ l i, l.val • q l 0 i = weierstrassBasePoint W L (P i))
    (step : ∀ l n i, l.val • q l (n+1) i = q l n i)

local notation "A" => Point (W.baseChange L)

def finiteKummerBound (C : ℕ) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ Q : I → A, (∀ i, N • Q i = weierstrassBasePoint W L (P i)) →
    ∃ H : AddSubgroup (I → killedBy N A), 0 < H.index ∧ H.index ≤ C ∧
      ∀ t ∈ H, ∃ g : weierstrassKernel W L N, ∀ i,
        Point.map (W' := W) g.val.toAlgHom (Q i) - Q i = (t i).val

private theorem descend_difference {N m b : ℕ} (hb : N = b * m)
    (g : weierstrassKernel W L N) (Q R : A) (h : N • Q = m • R) :
    Point.map (W' := W) g.val.toAlgHom R - R =
      b • (Point.map (W' := W) g.val.toAlgHom Q - Q) := by
  letI := weierstrassAction W L
  have he : N • (b • Q - R) = 0 := by
    rw [smul_sub, smul_comm N b, h, ← mul_smul, ← hb, sub_self]
  have hf : g.val • (b • Q - R) = b • Q - R := g.property ⟨_,he⟩
  change Point.map (W' := W) g.val.toAlgHom (b • Q - R) = _ at hf
  rw [map_sub,map_nsmul] at hf
  rw [smul_sub]
  exact sub_eq_sub_comm.mp (by rw [← neg_sub, ← neg_sub (b • Q),hf])

#check natCast_zsmul
#check QuotientAddGroup.mk_out
#check AddSubgroup.finiteIndex_iff
#check Nat.card_eq_fintype_card
#check Fintype.exists_embedding_nonempty_of_card_le
#check Function.Embedding.nonempty_of_card_le
#check Nat.factorial_dvd_factorial
#check Nat.dvd_factorial
end
end Q484.Height
