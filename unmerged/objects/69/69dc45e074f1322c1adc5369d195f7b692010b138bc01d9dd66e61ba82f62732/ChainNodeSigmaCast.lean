import Q484.HeightFull.MarkedUnitMapPoint
namespace Q484.JointCrystal
open Q484.HeightFull Q484.Height WeierstrassCurve.Affine
noncomputable section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
open scoped Classical
theorem chainPointCast {W W' : WeierstrassCurve.Affine F} (e : W = W') :
    ∃ f : W.Point ≃+ W'.Point, ∀ a, markedX (f a) = markedX a ∧ markedY (f a) = markedY a := by
  subst W'
  exact ⟨AddEquiv.refl _,fun _ => ⟨rfl,rfl⟩⟩
theorem chainNodeSigmaCast (g₂ g₃ : K) :
    ∃ f : Point ((markedShort g₂ g₃).baseChange F) ≃+
      (markedShort (algebraMap K F g₂) (algebraMap K F g₃)).Point,
      ∀ a, markedX (f a) = markedX a ∧ markedY (f a) = markedY a :=
  chainPointCast (markedShort_map (algebraMap K F) g₂ g₃)
theorem chainPointEqual [CharZero F] {W : WeierstrassCurve.Affine F} (a b : W.Point)
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : markedX a = markedX b) (hy : markedY a = markedY b) :
    a = b := by
  cases a with
  | zero => exact (ha rfl).elim
  | some x y h =>
    cases b with
    | zero => exact (hb rfl).elim
    | some u v h' =>
      change x = u at hx
      change (2:F)*y = 2*v at hy
      have e := mul_left_cancel₀ (by norm_num : (2:F) ≠ 0) hy
      subst u
      subst v
      rfl
#print axioms chainNodeSigmaCast
#print axioms chainPointEqual
end
end Q484.JointCrystal
