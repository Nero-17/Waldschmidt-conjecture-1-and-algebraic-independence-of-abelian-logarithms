import Q484.HeightFull.MarkedComplexEmbed
namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 1800000

private theorem markedArchTransportSome {D E : WeierstrassCurve.Affine ℂ}
    (he : D = E) (x y : ℂ) (h : E.Nonsingular x y) :
    ∃ k, (markedTransport he).symm (Point.some x y h) = Point.some x y k := by
  subst E
  exact ⟨h,rfl⟩

theorem markedArchUni {L : Type} [Field L] [Algebra L ℂ] (g₂ g₃ : L)
    {S X Y : ℂ → ℂ} {Λ : ℤ × ℤ →+ ℂ}
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (affine : ∀ z, S z ≠ 0 → ∃ h, proj z = Point.some (X z) (Y z/2) h)
    (zeros : ∀ z, S z = 0 ↔ proj z = 0)
    (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z)
    (surj : Function.Surjective proj) (F : Type) [Field F] [CharZero F]
    [Algebra L F] [Algebra F ℂ] [IsScalarTower L F ℂ] :
    let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj
    (∀ z, S z ≠ 0 → ∃ h, uni z = Point.some (X z) (Y z/2) h) ∧
    (∀ z, S z = 0 ↔ uni z = 0) ∧
    (∀ z, uni z = 0 ↔ ∃ a, Λ a = z) ∧ Function.Surjective uni ∧
    ∃ lg : ((markedShort g₂ g₃).baseChange F).Point → ℂ, ∀ a, uni (lg a) = complexPointEmbedding (markedShort g₂ g₃) F a := by
  intro move uni
  have hz (z : ℂ) : uni z = 0 ↔ proj z = 0 :=
    map_eq_zero_iff move.symm move.symm.injective
  have hs : Function.Surjective uni := move.symm.surjective.comp surj
  refine ⟨?_,fun z => (zeros z).trans (hz z).symm,fun z => (hz z).trans (exactness z),hs,?_⟩
  · intro z h
    obtain ⟨k,hk⟩ := affine z h
    change ∃ h, move.symm (proj z) = Point.some (X z) (Y z/2) h
    rw [hk]
    exact markedArchTransportSome (markedComplexCurve (F:=F) g₂ g₃) _ _ k
  · choose lg hl using fun a => hs (complexPointEmbedding (markedShort g₂ g₃) F a)
    exact ⟨lg,hl⟩
#print axioms markedArchUni
end Q484.HeightFull
