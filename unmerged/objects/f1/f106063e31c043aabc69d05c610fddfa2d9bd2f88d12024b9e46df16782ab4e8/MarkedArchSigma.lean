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

omit d in
def algebraicSlope (g : F) (x y : B → F) (a b : B) : F :=
  if x a = x b then (6*x b^2-g/2)/(2*y b) else (y a-y b)/(2*(x a-x b))

theorem slopeValue (a b : B) (r s : ℂ) (hr : d.proj r = d.emb a) (hs : d.proj s = d.emb b)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    coverSlope d.X d.Y r s = σ (algebraicSlope g₂ x y a b) := by
  unfold coverSlope algebraicSlope
  rw [d.ode s (d.nz b s hs hb),← d.hp a r hr ha,← d.hp b s hs hb,← d.hy a r hr ha,← d.hy b s hs hb]
  simp only [σ.injective.eq_iff,apply_ite σ,map_div₀,map_mul,map_sub,map_pow,map_ofNat]

theorem genericValue (a b c : B) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a+b ≠ 0) (hbc : b+c ≠ 0) (hac : a+c ≠ 0) (ht : a+b+c ≠ 0) :
    sigmaMultiply S (log a) (log b) (log c) =
      σ ((-algebraicSlope g₂ x y a b - algebraicSlope g₂ x y (a+b) c)⁻¹) := by
  have e (u v : B) : d.proj (log u + log v) = d.emb (u+v) := by rw [map_add,d.law,d.law,map_add]
  have t : d.proj (log a + log b + log c) = d.emb (a+b+c) := by rw [map_add,e,d.law,← map_add]
  apply inv_injective
  rw [sigmaMultiply_slopes d.disc d.periods.simple _ _ _ (d.nz a _ (d.law a) ha)
    (d.nz b _ (d.law b) hb) (d.nz c _ (d.law c) hc) (d.nz _ _ (e a b) hab)
    (d.nz _ _ (e b c) hbc) (d.nz _ _ (e a c) hac) (d.nz _ _ t ht),
    d.slopeValue _ _ _ _ (d.law a) (d.law b) ha hb,
    d.slopeValue _ _ _ _ (e a b) (d.law c) hab hc,map_inv₀,inv_inv,map_sub,map_neg]

theorem totalValue (a b c : B) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a+b ≠ 0) (ht : a+b+c = 0) :
    sigmaMultiply S (log a) (log b) (log c) = -1 := by
  have e : d.proj (log a + log b) = d.emb (a+b) := by rw [map_add,d.law,d.law,map_add]
  have t : d.proj (log c) = d.proj (-(log a + log b)) := by
    rw [map_neg,e,d.law,← map_neg,eq_neg_of_add_eq_zero_left ((add_comm _ _).trans ht)]
  rw [d.periods.mult_replace d.proj d.exactness rfl rfl t,
    d.periods.zero_total _ _ (fun z => d.disc.odd z trivial) (d.nz a _ (d.law a) ha)
      (d.nz b _ (d.law b) hb) (d.nz _ _ e hab)]

theorem zeroValue (a b : B) : sigmaMultiply S (log 0) (log a) (log b) = 1 := by
  have e : d.proj (log 0) = d.proj 0 := by rw [d.law,map_zero,map_zero]
  rw [d.periods.mult_replace d.proj d.exactness e rfl rfl,d.periods.zero_first]

end MarkedArchSigmaData

theorem markedArchSigmaTransfer (D : SigmaExtension B F)
    (d : MarkedArchSigmaData σ g₂ x y S log) (f : MarkedArchSigmaData τ g₂ x y T lg)
    (realize : ∀ a b c, σ ((D.μ a b c).toMul : F) = sigmaMultiply S (log a) (log b) (log c))
    (a b c : B) : τ ((D.μ a b c).toMul : F) = sigmaMultiply T (lg a) (lg b) (lg c) := by
  suffices h : ∃ t : F, sigmaMultiply S (log a) (log b) (log c) = σ t ∧
      sigmaMultiply T (lg a) (lg b) (lg c) = τ t by
    obtain ⟨t,e,h⟩ := h
    rw [σ.injective ((realize a b c).trans e),h]
  by_cases ha : a = 0
  · subst a
    exact ⟨1,by rw [d.zeroValue,map_one],by rw [f.zeroValue,map_one]⟩
  by_cases hb : b = 0
  · subst b
    exact ⟨1,by rw [d.periods.swap,d.zeroValue,map_one],by rw [f.periods.swap,f.zeroValue,map_one]⟩
  by_cases hc : c = 0
  · subst c
    exact ⟨1,by rw [← d.periods.cycle,d.zeroValue,map_one],by rw [← f.periods.cycle,f.zeroValue,map_one]⟩
  have opp (u v w : B) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (h : u+v = 0) :
      ∃ t : F, sigmaMultiply S (log u) (log v) (log w) = σ t ∧
        sigmaMultiply T (lg u) (lg v) (lg w) = τ t := by
    by_cases e : w = u
    · subst w
      exact ⟨_,d.repeatedValue u v hu h,f.repeatedValue u v hu h⟩
    by_cases p : w = v
    · subst w
      rw [d.periods.swap,f.periods.swap]
      have k := (add_comm v u).trans h
      exact ⟨_,d.repeatedValue v u hv k,f.repeatedValue v u hv k⟩
    exact ⟨_,d.oppositeValue u v w hu hw h e p,f.oppositeValue u v w hu hw h e p⟩
  by_cases hab : a+b = 0
  · exact opp a b c ha hb hc hab
  by_cases hbc : b+c = 0
  · rw [d.periods.cycle,f.periods.cycle]
    exact opp b c a hb hc ha hbc
  by_cases hac : a+c = 0
  · rw [d.periods.swap,d.periods.cycle,f.periods.swap,f.periods.cycle]
    exact opp a c b ha hc hb hac
  by_cases ht : a+b+c = 0
  · exact ⟨-1,by rw [d.totalValue a b c ha hb hab ht,map_neg,map_one],
      by rw [f.totalValue a b c ha hb hab ht,map_neg,map_one]⟩
  exact ⟨_,d.genericValue a b c ha hb hc hab hbc hac ht,f.genericValue a b c ha hb hc hab hbc hac ht⟩

#print axioms markedArchSigmaTransfer
end
end Q484.HeightFull

