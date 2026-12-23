import Q484.Height.RigidFrame
import Q484.Height.BettiCompare
import Q484.Height.CharacterPull

namespace Q484.Height
set_option maxHeartbeats 1600000

theorem n18PicardWeil {I A T L Γ : Type} [LinearOrder I] [AddCommGroup A]
    [AddCommGroup T] [Field L] [Group Γ] [DistribMulAction Γ A] [DistribMulAction Γ T]
    (N : ℕ) [Fact N.Prime] (j : PairIndex I) (P : I → A) (Q : I → A)
    (hQ : ∀ k, N • Q k = P k) (fixed : ∀ k, ∀ g : Γ, g • P k = P k)
    (inc : Additive Lˣ →+ T) (p : T →+ A)
    (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))
    (D : RigidFrame N (P j.val.2) ⟨Q j.val.2,hQ j.val.2⟩ (fixed j.val.2) inc p e)
    (E : Matrix (Fin 2) (Fin 2) ℤ) (skew : ∀ i k, E i k = -E k i) (unit : IsUnit E.det)
    (π : ℤ × ℤ →+ killedBy N A) (surj : Function.Surjective π)
    (ker : ∀ z : ℤ × ℤ, π z = 0 ↔ ∃ w : ℤ × ℤ, z = N • w)
    (ζ : Lˣ) (hζ : IsPrimitiveRoot ζ N) (alt : ∀ v, e v v = 0)
    (comparison : (e (π (1,0)) (π (0,1))).val.toMul = ζ ^ (-E 0 1))
    (g : Γ) (fixTor : ∀ y : killedBy N A, torsionTranslate N g y = y) :
    let basis := bettiBasis N π surj ker
    let root := bettiRoot N ζ hζ
    let B := weilTransfer N root basis e
    let q := fun k => basis (divisionJump N (P k) (Q k) (hQ k) (fixed k) g)
    let s := D.toRigidPull.sectionMap
    ∀ x : I → ZMod N × ZMod N, ∃ z : killedBy N (Additive Lˣ),
      s (basis.symm (x j.val.1)) - torsionTranslate N g (s (basis.symm (x j.val.1))) =
        torsionProjection N inc z ∧
      root z = B (q j.val.2) (x j.val.1) ∧
      root z = -(((-E 0 1 : ℤ) : ZMod N) * markDet (x j.val.1) (q j.val.2)) := by
  intro basis root B q s x
  let a := basis.symm (x j.val.1)
  let t := divisionJump N (P j.val.2) (Q j.val.2) (hQ j.val.2) (fixed j.val.2) g
  have hs : torsionTranslate N g (s a) - s (torsionTranslate N g a) =
      torsionProjection N inc (e (torsionTranslate N g a) t) :=
    D.toRigidPull.transport g a
  rw [fixTor a] at hs
  refine ⟨-(e a t), ?_, ?_, ?_⟩
  · rw [map_neg, ← hs, neg_sub]
  · have h := alt (a + t)
    simp only [map_add, AddMonoidHom.add_apply, alt, zero_add, add_zero] at h
    have ht : -(e a t) = e t a := by
      exact (eq_neg_of_add_eq_zero_left h).symm
    rw [ht]
    change root (e t a) = weilTransfer N root basis e (basis t) (x j.val.1)
    rw [weilTransfer_apply, AddEquiv.symm_apply_apply]
  · have hc := (betti_compare E skew unit N π surj ker ζ hζ e alt comparison).2
    have he := oriented_weil B (weilTransfer_alt N root basis e alt) (x j.val.1) (basis t)
    have h0 : B (1,0) (0,1) = ((-E 0 1 : ℤ) : ZMod N) := hc
    rw [h0] at he
    unfold B at he
    rw [weilTransfer_apply, AddEquiv.symm_apply_apply] at he
    rw [map_neg]
    exact congrArg Neg.neg he
end Q484.Height
