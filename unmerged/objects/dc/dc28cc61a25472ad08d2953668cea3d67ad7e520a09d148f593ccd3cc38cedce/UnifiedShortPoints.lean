import Q484.SignedDirection.UnifiedMarks
import Q484.JointCrystal.Entry75ShortBaseChange

namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Signed
variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
set_option maxHeartbeats 2000000

noncomputable def windowShortEquiv (W : WeierstrassCurve.Affine K) [W.IsElliptic] :
    W.Point ≃+ (markedShort (W.c₄/12) (W.c₆/216)).Point := by
  letI := entry75ShortElliptic W
  exact gridModelEquiv W (markedShort (W.c₄/12) (W.c₆/216)) rfl rfl rfl
    (by simp only [markedShort]; ring) (by simp only [markedShort]; ring)

theorem windowShortIndependent (Wint : WeierstrassCurve.Affine ℤ)
    [Module.Finite ℤ (Wint.baseChange ℚ).Point]
    {A : Type} [AddCommGroup A] (e : (Wint.baseChange K).Point ≃+ A)
    (mult : ℕ) (hmult : 0 < mult) :
    LinearIndependent ℤ (fun i => e (windowDirectionPoints (K:=K) Wint mult i)) := by
  have h := windowBernardiToKIndependent (Wint.baseChange ℚ) (windowIntegralEquiv Wint) K mult hmult
  exact h.map' (f := e.toIntLinearEquiv.toLinearMap) (LinearMap.ker_eq_bot.mpr e.injective)

#print axioms windowShortEquiv
#print axioms windowShortIndependent
end Q484.JointCrystal
