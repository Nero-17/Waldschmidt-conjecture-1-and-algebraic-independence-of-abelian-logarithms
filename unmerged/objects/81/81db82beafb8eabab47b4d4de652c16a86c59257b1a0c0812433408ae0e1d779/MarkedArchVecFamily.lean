import Q484.HeightFull.MarkedArchVecUniform
namespace Q484.HeightFull
open Filter Topology Q484.Height
set_option maxHeartbeats 1200000
variable {G H B : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup B]

theorem markedArchVecFamily {Idx : Type} [Fintype Idx] (expV : ℂ × ℂ →+ G) (u : ℂ →+ H)
    (sectionV : H → G) (inc : ℂ →+ G) (ζ : ℂ → ℂ)
    (ch : ∀ a b, u a ≠ 0 → expV (a,b + ζ a) = sectionV (u a) + inc b)
    (P : FW.Periods) (lam eta : ℤ × ℤ →+ ℂ)
    (eq : ∀ k, lam k = FW.period P k)
    (exactness : ∀ z, u z = 0 ↔ ∃ k, lam k = z)
    (vertical : ∀ a, expV (0,a) = 0 → a = 0)
    (periodV : ∀ k, expV (lam k,eta k) = 0)
    (proj : ∀ a b, expV (a,b) = 0 → u a = 0)
    (surj : ∀ b, ∃ z, u z = b)
    (Z T : Idx → ℂ) (reg : ∀ p, u p ≠ 0 → ContinuousAt ζ p)
    (pole : ∀ p, u p = 0 → ∃ g : ℂ → ℂ, ContinuousAt g p ∧
      ∀ᶠ z in 𝓝 p, z ≠ p → (z-p)*ζ z = g z)
    {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) :    ∃ C : ℝ, 1 ≤ C ∧ ∀ {B : Type} [AddCommGroup B] (emb : B →+ H),
    ∀ i : Idx, ∀ (N r : ℕ), 0 < N → r ≤ N →
    ∀ b, archAway u emb (δ/N) b →
    ∀ v : ℂ, N • (sectionV (emb b) + inc v) = r • expV (Z i,T i) → ‖v‖ ≤ C * N := by
  classical
  choose C hc hb using fun i => markedArchVecUniform expV u (AddMonoidHom.id H)
    sectionV inc ζ ch P lam eta eq exactness vertical periodV proj surj (Z i) (T i) reg pole hd hd1
  refine ⟨1 + ∑ i, C i, le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hc i)), ?_⟩
  intro B _ emb i N r hn hr b away v h
  have hsum : C i ≤ ∑ j, C j := Finset.single_le_sum (f := C) (fun j _ => hc j) (Finset.mem_univ i)
  exact (hb i N r hn hr (emb b) away v h).trans
    (mul_le_mul_of_nonneg_right (hsum.trans (le_add_of_nonneg_left zero_le_one)) (Nat.cast_nonneg N))
#print axioms markedArchVecFamily
end Q484.HeightFull
