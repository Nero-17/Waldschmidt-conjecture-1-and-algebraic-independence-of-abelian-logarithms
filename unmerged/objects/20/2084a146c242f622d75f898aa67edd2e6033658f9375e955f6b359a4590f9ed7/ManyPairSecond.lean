import Q484.JointCrystal.ManyPairVectorFamily
import Q484.HeightFull.GridVectorDivision
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry WeierstrassCurve.Affine Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {K F T : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [Algebra F ℂ] [DecidableEq F] [AddCommGroup T] {N : ℕ} [NeZero N]
    (M : ManyNodeVectorModel K) (W : WeierstrassCurve.Affine K)
    (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (φ : M.A.pointsOver F →+ Point (W.baseChange F))

theorem manyPairSecond
    (u : ℂ →+ Point ((W.baseChange F).baseChange ℂ))
    (ζ : ℂ → ℂ) (expV : ℂ × ℂ →+ T)
    (sectionV : Point ((W.baseChange F).baseChange ℂ) → T) (inc : ℂ →+ T)
    (vertical : ∀ a, expV (0,a) = 0 → a = 0)
    (chart : ∀ a b, u a ≠ 0 → expV (a,b + ζ a) = sectionV (u a) + inc b)
    (readV : ∀ y : killedBy N (M.A.pointsOver F), y.val ≠ 0 →
      N • (sectionV (complexPointEmbedding W F (φ y.val)) +
        inc (algebraMap F ℂ (M.value (M.pure β y.val)))) = 0)
    (p : killedBy N (W.baseChange F).Point) (hp : p.val ≠ 0)
    (y : killedBy N (M.A.pointsOver F)) (hy : φ y.val = p.val)
    (a b z t : ℂ) (period : expV (a,b) = 0)
    (hz : z = a / N) (ht : t = b / N)
    (hu : u z = complexPointEmbedding W F p.val) :
    algebraMap F ℂ (M.value (M.pure β y.val)) = t - ζ z := by
  have hy' : y.val ≠ 0 := fun e => hp (hy.symm.trans (by rw [e,map_zero]))
  have h₀ : u z ≠ 0 := by
    rw [Ne,hu,map_eq_zero_iff _ (complexPointEmbedding_injective W F)]
    exact hp
  have h := readV y hy'
  rw [hy,← hu,← chart _ _ h₀] at h
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine gridVectorDivision expV vertical (N:=N) (k:=0) (q:=0) (r:=0) (z:=z) (t:=t)
    period ?_ ?_ _ ?_ _ ζ rfl
  · rw [hz,Nat.cast_zero,zero_mul,zero_add,mul_div_cancel₀ _ hn]
  · rw [ht,Nat.cast_zero,zero_mul,zero_add,mul_div_cancel₀ _ hn]
  · rw [zero_smul]
    exact h

#print axioms manyPairSecond
end
end Q484.JointCrystal

