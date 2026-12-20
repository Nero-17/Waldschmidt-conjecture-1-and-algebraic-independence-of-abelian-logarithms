import Q484.SignedFull.DirectPsiRowField
import Q484.MixedFull.CharacterFrequency

namespace Q484.Katz
open Q484.Mixed
open scoped Q484.Signed.Direct

theorem entry77GridIncoming {L α β : Type} [Field L] {p n : ℕ} [NeZero n]
    (d : ℕ) (σ : L →+* ℂ) (ζ : L)
    (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod n)) (hp : p.Prime) (hn : ¬ p ∣ n) :
    let G := Multiplicative (Fin d → ZMod n)
    ∃ χ : G → G →* Lˣ, (∀ x y, (χ x y : L) = ζ ^ (dotProduct x.toAdd y.toAdd).val) ∧
      (∀ t : α × β, Function.Injective ((fun _ : α × β => χ) t)) ∧
      ζ ^ n = 1 ∧ ¬ p ∣ Fintype.card G := by
  have hroot : ζ ^ n = 1 := by
    apply σ.injective
    rw [map_pow, map_one, divisionRoot_exp σ ζ hζ]
    exact (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one
  obtain ⟨χ, hi, _, hv⟩ := divisionCharacter d σ ζ hζ hroot
  refine ⟨χ, hv, fun _ => hi, hroot, ?_⟩
  change ¬ p ∣ Fintype.card (Multiplicative (Fin d → ZMod n))
  rw [Fintype.card_congr (Multiplicative.toAdd : Multiplicative (Fin d → ZMod n) ≃ _),
    Fintype.card_fun, Fintype.card_fin, ZMod.card]
  exact fun h => hn (hp.dvd_of_dvd_pow h)

theorem entry77GridPrice {ι : Type} (p J₁ r : ℕ) (full : Finset ι) (left : ℝ) :
    (2:ℝ)^(Real.logb 2 p * ((J₁ + full.card * (r-1) : ℕ) : ℝ)) ≤
      (2:ℝ)^(max 0 (max left (Real.logb 2 p * ((J₁ + full.card * (r-1) : ℕ) : ℝ)))) :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))

#print axioms entry77GridIncoming
#print axioms entry77GridPrice
end Q484.Katz
