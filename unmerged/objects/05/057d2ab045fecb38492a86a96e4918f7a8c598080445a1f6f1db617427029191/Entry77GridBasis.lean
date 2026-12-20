import Q484.Katz.Entry77GridAffine
import Q484.Height.PeriodReduction
namespace Q484.Katz
open Q484.Height WeierstrassCurve.Affine
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option quotPrecheck false

def entry77GridPair (N : ℕ) : (Fin 2 → ZMod N) ≃+ (ZMod N × ZMod N) where
  toFun t := (t 0,t 1)
  invFun t := ![t.1,t.2]
  left_inv t := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable {L F K : Type} [Field L] [Field F] [Field K] [CharZero K]
    [Algebra L F] [Algebra F ℂ] [Algebra F K] [DecidableEq F] [DecidableEq K]
    (W : WeierstrassCurve.Affine L)
variable (U : WeierstrassCurve K) [U.IsElliptic] [(((W.baseChange F).baseChange K)).IsElliptic]
    (h1 : (((W.baseChange F).baseChange K)).a₁ = 0) (h2 : (((W.baseChange F).baseChange K)).a₂ = 0) (h3 : (((W.baseChange F).baseChange K)).a₃ = 0)
    (h4 : (((W.baseChange F).baseChange K)).a₄ = -U.((W.baseChange F).baseChange ℂ)₄/48) (h6 : (((W.baseChange F).baseChange K)).a₆ = -U.((W.baseChange F).baseChange ℂ)₆/864)
    (π : ℂ →+ (((W.baseChange F).baseChange ℂ)).Point) (Λ : ℤ × ℤ →+ ℂ)
    (sur : Function.Surjective π) (inj : Function.Injective Λ)
    (ker : ∀ z, π z = 0 ↔ ∃ a, Λ a = z)
    (N : ℕ) [NeZero N]
    (ha : Nat.card (killedBy N (W.baseChange F).Point) = N ^ 2)
    (hk : Nat.card (killedBy N U.toAffine.Point) = N ^ 2)

include sur inj ker ha hk in
theorem entry77GridBasis :
    ∃ e : (Fin 2 → ZMod N) ≃+ killedBy N U.toAffine.Point, ∀ t, t ≠ 0 →
      ∃ x y : F,
        (∃ h, π ((N : ℚ)⁻¹ • Λ ((t 0).val,(t 1).val)) =
          .some (algebraMap F ℂ x) (algebraMap F ℂ y) h) ∧
        (∃ h, gridModelEquiv U.toAffine ((W.baseChange F).baseChange K) h1 h2 h3 h4 h6 (e t).val =
          .some (algebraMap F K x) (algebraMap F K y) h) := by
  let b := gridModelEquiv U.toAffine ((W.baseChange F).baseChange K) h1 h2 h3 h4 h6
  let m := Point.baseChange (W' := W.baseChange F) F K
  have hm : Function.Injective m := by
    refine (injective_iff_map_eq_zero m).mpr ?_
    rintro (_ | ⟨x,y,h⟩) he
    · rfl
    · cases he
  let f := b.symm.toAddMonoidHom.comp m
  let a := (entry77GridPair N).trans
    (algebraicBettiBasis W F π Λ sur inj ker N (NeZero.ne N) ha).symm
  let l := complexTorsionEquiv N (NeZero.ne N) f (b.symm.injective.comp hm) ha hk
  refine ⟨a.trans l,?_⟩
  intro t ht
  have hc : complexPointEmbedding W F (a t).val =
      π ((N : ℚ)⁻¹ • Λ ((t 0).val,(t 1).val)) := by
    have he : a t = algebraicPeriod W F π Λ sur inj ker N (NeZero.ne N) ha
        ((t 0).val,(t 1).val) := by
      apply (algebraicBettiBasis W F π Λ sur inj ker N (NeZero.ne N) ha).injective
      unfold a
      rw [AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
      unfold algebraicBettiBasis
      rw [bettiBasis_apply]
      change (t 0,t 1) = ((((t 0).val : ℤ) : ZMod N),(((t 1).val : ℤ) : ZMod N))
      simp
    rw [he]
    exact algebraicPeriod_complex W F π Λ sur inj ker N (NeZero.ne N) ha _
  have hl : b ((a.trans l) t).val = m (a t).val := b.apply_symm_apply _
  cases hp : (a t).val with
  | zero =>
    exact (ht (a.injective ((show a t = 0 from Subtype.ext hp).trans (map_zero a).symm))).elim
  | some x y h =>
    rw [hp] at hc hl
    refine ⟨x,y,?_,?_⟩
    · rw [← hc]
      exact ⟨_,rfl⟩
    · change ∃ h, b ((a.trans l) t).val = .some _ _ h
      rw [hl]
      exact ⟨_,rfl⟩
#print axioms entry77GridBasis
end
end Q484.Katz

