import Q484.JointCrystal.Entry75ShortComplex
import Q484.JointCrystal.Entry75ShortGalois
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull WeierstrassCurve.Affine
noncomputable section
variable {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (L : Type) [Field L] [CharZero L] [DecidableEq L] [Algebra K L] [Algebra L ℂ]
local notation "D" => (markedShort (W.c₄/12) (W.c₆/216))
local notation "B" => (W.baseChange L)
set_option quotPrecheck false
local notation "E" => ((W.baseChange L).baseChange ℂ)
local notation "S" => (((D).baseChange L).baseChange ℂ)

def entry75Conjugate {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (e : X ≃+ Y) (a : AddMonoid.End X) : AddMonoid.End Y :=
  e.toAddMonoidHom.comp (a.comp e.symm.toAddMonoidHom)

theorem entry75Conjugate_apply {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (e : X ≃+ Y) (a : AddMonoid.End X) (x : X) :
    entry75Conjugate e a (e x) = e (a x) := by
  change e (a (e.symm (e x))) = _
  rw [e.symm_apply_apply]

theorem entry75ShortAction (a : AddMonoid.End (B).Point) (f : AddMonoid.End (E).Point)
    (comm : ∀ x, complexPointEmbedding W L (a x) = f (complexPointEmbedding W L x))
    (exp : ℂ →+ (E).Point) (t : ℂ) (mul : ∀ z, f (exp z) = exp (t*z)) :
    let e := entry75ShortBaseChange W L
    let c := entry75ShortComplexEquiv W L
    (∀ y, complexPointEmbedding D L (entry75Conjugate e a y) =
      entry75Conjugate c f (complexPointEmbedding D L y)) ∧
    (∀ z, entry75Conjugate c f (c (exp z)) = c (exp (t*z))) ∧
    (∀ n : ℤ, (∀ y, entry75Conjugate e a y = n • y) ↔ ∀ x, a x = n • x) := by
  intro e c
  refine ⟨?_,fun z => by rw [entry75Conjugate_apply,mul],?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [entry75Conjugate_apply,entry75ShortComplex W L (a x),entry75ShortComplex W L x,comm]
    exact (entry75Conjugate_apply c f _).symm
  · intro n
    constructor
    · intro h x
      apply e.injective
      rw [← entry75Conjugate_apply,h,map_zsmul]
    · intro h y
      obtain ⟨x,rfl⟩ := e.surjective y
      rw [entry75Conjugate_apply,h,map_zsmul]
#print axioms entry75ShortAction
end
end Q484.JointCrystal
