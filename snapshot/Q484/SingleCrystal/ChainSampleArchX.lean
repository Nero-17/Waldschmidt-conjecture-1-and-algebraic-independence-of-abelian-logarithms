import Q484.SingleCrystal.ChainSampleArchBlock
import Q484.HeightFull.MarkedArchCurveX
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Finset
open scoped Classical
set_option maxHeartbeats 1800000

theorem curveSampleArchX {B T J : Type} [AddCommGroup B] [AddCommGroup T] [Fintype J]
    (π : ℂ →+ T) (Λ quasi : ℤ × ℤ →+ ℂ) (onto : Function.Surjective π)
    (hinj : Function.Injective Λ) (exactness : ∀ w, π w = 0 ↔ ∃ a, Λ a = w)
    (ω₁ ω₂ : ℂ) (period_eq : ∀ k, Λ k = k.1 * ω₁ + k.2 * ω₂)
    (span : ∀ z : ℂ, ∃ a b : ℝ, z = a * ω₁ + b * ω₂)
    (K : Set ℂ) (hK : IsCompact K) (cover : ∀ t, ∃ z ∈ K, π z = t)
    (S U : ℂ → ℂ) (h : SigmaPeriods S Λ quasi) (hu : Continuous U)
    (hz : ∀ z, S z = 0 → π z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} [NeZero N]
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (emb : B →+ T) (_ : Function.Injective emb) (X : B → ℂ)
    (_ : ∀ b z, b ≠ 0 → π z = emb b → S z ≠ 0 → X b = U z / S z ^ 2)
    (D : J → B) (x : B) (e : (Fin 2 → ZMod N) ≃ (ZMod N × ZMod N)),
    ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ Fintype.card (Option (Bool × J)) ∧
      ∀ a ∉ bad, let y := x + (β.symm (e a)).val
        y ≠ 0 ∧ ‖X y‖ ≤ C*N^2 ∧ ∀ j, y + D j ≠ 0 ∧ y - D j ≠ 0 ∧
          ‖X (y + D j)‖ ≤ C*N^2 ∧ ‖X (y - D j)‖ ≤ C*N^2 := by
  obtain ⟨ρ,hr,_,grid⟩ := curveSampleArchBlock (B:=B) (J:=J) π Λ onto hinj exactness
    ω₁ ω₂ period_eq span
  obtain ⟨C,hC,bound⟩ := markedArchCurveX π K hK cover S U h hu hz
  refine ⟨C/ρ^2,by positivity,?_⟩
  intro N _ β emb hemb X eq D x e
  obtain ⟨bad,hbad,safe⟩ := grid β emb hemb D x e
  refine ⟨bad,hbad,?_⟩
  intro a ha y
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have he := div_pos hr hn
  have H (b : B) (hb : archAway π emb (ρ/N) b) : ‖X b‖ ≤ C/ρ^2*N^2 := by
    refine (bound emb X eq he b hb).trans_eq ?_
    rw [div_pow,div_div_eq_mul_div]
    ring
  obtain ⟨hy,hj⟩ := safe a ha
  exact ⟨hy.ne he,H y hy,fun j =>
    ⟨(hj j).1.ne he,(hj j).2.ne he,H _ (hj j).1,H _ (hj j).2⟩⟩
#print axioms curveSampleArchX
end Q484.JointCrystal
