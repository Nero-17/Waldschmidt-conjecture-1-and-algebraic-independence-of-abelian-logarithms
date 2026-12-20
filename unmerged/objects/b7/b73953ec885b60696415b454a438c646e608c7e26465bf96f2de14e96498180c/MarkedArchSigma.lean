import Q484.HeightFull.SigmaPairAction
import Q484.HeightFull.SigmaChordFormula
import Q484.HeightFull.SigmaExtension

namespace Q484.HeightFull
open Q484.HeightGrid Q484.Height
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {F B : Type} [Field F] [AddCommGroup B]

structure MarkedArchSigmaData (σ : F →+* ℂ) (g₂ : F) (x y : B → F) (S : ℂ → ℂ) (log : B → ℂ) where
  C : Type
  [group : AddCommGroup C]
  A : ℂ → ℂ
  X : ℂ → ℂ
  Y : ℂ → ℂ
  ζ : ℂ → ℂ
  disc : SlopeDisc S A X Y ζ ⊤
  emb : B →+ C
  proj : ℂ →+ C
  Λ : ℤ × ℤ →+ ℂ
  quasi : ℤ × ℤ →+ ℂ
  periods : SigmaPeriods S Λ quasi
  exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z
  law : ∀ a, proj (log a) = emb a
  nz : ∀ a z, proj z = emb a → a ≠ 0 → S z ≠ 0
  hp : ∀ a z, proj z = emb a → a ≠ 0 → σ (x a) = X z
  hy : ∀ a z, proj z = emb a → a ≠ 0 → σ (y a) = Y z
  ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - σ g₂ / 2

attribute [local instance] MarkedArchSigmaData.group
variable {σ τ : F →+* ℂ} {g₂ : F} {x y : B → F} {S T : ℂ → ℂ} {log lg : B → ℂ}
namespace MarkedArchSigmaData
variable (d : MarkedArchSigmaData σ g₂ x y S log)
include d

theorem repeatedValue (a b : B) (ha : a ≠ 0) (hab : a+b = 0) :
    sigmaMultiply S (log a) (log b) (log a) =
      σ (-(if a+a = 0 then -(6*x a^2-g₂/2)/2 else -y a)⁻¹) := by
  have hz := d.nz a _ (d.law a) ha
  have eb : d.proj (log b) = d.proj (-(log a)) := by
    rw [map_neg,d.law,d.law,← map_neg,eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hab)]
  rw [d.periods.mult_replace d.proj d.exactness rfl eb rfl,
    d.periods.repeated _ (fun z => d.disc.odd z trivial) hz,map_neg,map_inv₀]
  congr 2
  have e : d.proj (2*log a) = d.emb (a+a) := by rw [two_mul,map_add,d.law,map_add]
  by_cases h : a+a = 0
  · rw [h,map_zero] at e
    obtain ⟨i,hi⟩ := (d.exactness _).mp e
    obtain ⟨k,_,hk⟩ := d.periods.shift i
    have hzero : S (2*log a) = 0 := by simpa [hi,d.periods.zero] using hk 0
    have he := d.periods.sigma_double_zero (d.periods.difference_on d.disc)
      (fun z => d.disc.dx z trivial) _ hz (d.disc.dy _ trivial hz) hzero
    rw [sigmaLead,if_pos hzero,if_pos h,map_div₀,map_neg,map_sub,map_mul,map_pow,map_div₀,
      map_ofNat,map_ofNat,d.hp a _ (d.law a) ha,← d.ode _ hz]
    apply (div_eq_div_iff (pow_ne_zero 4 hz) two_ne_zero).mpr
    linear_combination he
  · rw [sigmaLead,if_neg (d.nz _ _ e h),if_neg h,map_neg,d.hy a _ (d.law a) ha,
      d.periods.sigma_double (d.periods.difference_on d.disc) (fun z => d.disc.dx z trivial) _ hz,
      mul_div_cancel_right₀ _ (pow_ne_zero 4 hz)]

theorem oppositeValue (a b c : B) (ha : a ≠ 0) (hc : c ≠ 0) (hab : a+b = 0)
    (hn : c ≠ a) (hp : c ≠ b) :
    sigmaMultiply S (log a) (log b) (log c) = σ (-(x a - x c)⁻¹) := by
  have sa := d.nz a _ (d.law a) ha
  have sc := d.nz c _ (d.law c) hc
  have eb : b = -a := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hab)
  have ev : d.proj (log b) = d.proj (-(log a)) := by rw [map_neg,d.law,d.law,← map_neg,eb]
  have h₁ := d.nz (c+a) (log c + log a) (by rw [map_add,d.law,d.law,map_add])
    (by rwa [Ne,add_eq_zero_iff_eq_neg,← eb])
  have h₂ := d.nz (c-a) (log c - log a) (by rw [map_sub,d.law,d.law,map_sub]) (sub_ne_zero.mpr hn)
  rw [d.periods.mult_replace d.proj d.exactness rfl ev rfl,map_neg,map_inv₀,map_sub,
    d.hp a _ (d.law a) ha,d.hp c _ (d.law c) hc,
    d.periods.opposite _ _ (fun t => d.disc.odd t trivial) sa sc,sigmaLead,if_neg h₁,sigmaLead,if_neg h₂,
    d.periods.difference_on d.disc _ _ sc sa, mul_comm (S (log a) ^ 2),neg_div,
    ← one_div,← mul_div_mul_right 1 _ (mul_ne_zero (pow_ne_zero 2 sc) (pow_ne_zero 2 sa)),one_mul]

