import JPNSevenChart
namespace Q484.Curve
variable {F S L : Type} [Field F] [CommRing S] [IsDomain S] [Field L] [Algebra F S] [Algebra F L]
variable (x : S →ₐ[F] L) (t : S) (ht : Transcendental F (x t)) (h : Algebra.trdeg F S ≤ 1)
noncomputable def n7_hit_fraction : FractionRing S →+* L :=
  IsFractionRing.lift (g := x.toRingHom) (n7_hit_trdeg_injective x t ht h)
theorem n7_hit_fraction_apply (a : S) :
    n7_hit_fraction x t ht h (algebraMap S (FractionRing S) a) = x a := by
  unfold n7_hit_fraction
  rw [IsFractionRing.lift_algebraMap_apply] <;> rfl
theorem n7_hit_fraction_div (a b : S) :
    n7_hit_fraction x t ht h (algebraMap S (FractionRing S) a / algebraMap S (FractionRing S) b) = x a / x b := by
  rw [map_div₀, n7_hit_fraction_apply, n7_hit_fraction_apply]
theorem n7_hit_fraction_injective :
    Function.Injective (n7_hit_fraction x t ht h) := (n7_hit_fraction x t ht h).injective
include ht h in
theorem n7_hit_trdeg_chart_cancel (a b : S) (ha : a ≠ 0) (hb : b ≠ 0) :
    (x a / x b) * (x b / x a) = 1 ∧
    (x b / x a) * (x a / x b) = 1 ∧
    (∀ y z : L, (x a / x b) * y = (x a / x b) * z ↔ y = z) ∧
    (∀ y : L, (x a / x b) * y = 0 ↔ y = 0) := by
  have hn := n7_hit_trdeg_fraction x t ht h a b ha hb
  have hi : (x a / x b) * (x b / x a) = 1 := by
    simpa only [inv_div] using mul_inv_cancel₀ hn
  refine ⟨hi, (mul_comm _ _).trans hi, ?_, ?_⟩
  · intro y z
    exact ⟨fun e => mul_left_cancel₀ hn e, fun e => congrArg ((x a / x b) * ·) e⟩
  · intro y
    simp [mul_eq_zero, hn]
end Q484.Curve
