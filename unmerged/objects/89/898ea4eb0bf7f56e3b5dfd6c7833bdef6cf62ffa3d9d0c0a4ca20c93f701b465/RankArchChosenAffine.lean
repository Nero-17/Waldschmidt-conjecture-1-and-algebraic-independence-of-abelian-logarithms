import Q484.HeightFull.MarkedComplexEmbed
namespace Q484.HeightFull
open WeierstrassCurve.Affine
open scoped Classical
variable {K H : Type} [Field K] [CharZero K] [Algebra K ℂ] [AddCommGroup H]

private theorem rankArchAffineTransport {W W' : WeierstrassCurve.Affine ℂ} (e : W = W')
    (x y : ℂ) (h : W'.Nonsingular x y) :
    ∃ k, (markedTransport e).symm (Point.some x y h) = Point.some x y k := by
  subst W'
  exact ⟨h,rfl⟩

theorem rankArchChosenAffine (L : Type) [Field L] [CharZero L] [Algebra K L] [Algebra L ℂ]
    [IsScalarTower K L ℂ] (g₂ g₃ : K)
    (u : H ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (projC : ℂ →+ H) (S X Y : ℂ → ℂ) :
    let moveL := markedTransport (markedComplexCurve (F:=K) g₂ g₃)
    let proj := moveL.toAddMonoidHom.comp (u.toAddMonoidHom.comp projC)
    let φ := u.trans (moveL.trans (markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)).symm)
    let ψ := (markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)).trans
      (markedTransport (markedComplexCurve (F:=L) g₂ g₃)).symm
    let exp := ψ.toAddMonoidHom.comp (φ.toAddMonoidHom.comp projC)
    (∀ t, S t ≠ 0 → ∃ he, proj t = Point.some (X t) (Y t/2) he) →
      ∀ t, S t ≠ 0 → ∃ he, exp t = Point.some (X t) (Y t/2) he := by
  intro moveL proj φ ψ exp aff t ht
  obtain ⟨h,e⟩ := aff t ht
  let f := markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)
  let g := markedTransport (markedComplexCurve (F:=L) g₂ g₃)
  change ∃ k, g.symm (f (f.symm (proj t))) = Point.some (X t) (Y t/2) k
  rw [f.apply_symm_apply,e]
  exact rankArchAffineTransport _ _ _ h

#print axioms rankArchChosenAffine
end Q484.HeightFull
