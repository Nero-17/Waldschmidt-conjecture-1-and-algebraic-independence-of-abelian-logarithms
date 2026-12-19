import Q484.MixedSlots.FirstVeluSumGround

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.Crystal WeierstrassCurve.Affine Filter MvPolynomial
attribute [local instance] weierstrassAction

theorem firstVeluKernelGround {F L : Type} [Field F] [Field L] [Algebra F L]
    [IsGalois F L] [DecidableEq L]
    (E T : WeierstrassCurve.Affine F) [E.IsElliptic] [T.IsElliptic]
    [Infinite (Point (E.baseChange L))]
    (u : Point (E.baseChange L) →+ Point (T.baseChange L))
    [Fintype u.ker] [DecidableEq u.ker]
    (p q : Bool → MvPolynomial Bool F)
    (rat : ∀ᶠ x in cofinite, u x ≠ 0 ∧ ∀ b,
      aeval (affineCoords _ x) (q b) ≠ 0 ∧
      affineCoords _ (u x) b = aeval (affineCoords _ x) (p b) /
        aeval (affineCoords _ x) (q b)) :
    ∃ S : F, algebraMap F L S =
      ∑ P ∈ Finset.univ.erase (0 : u.ker), affineCoords _ P.val false := by
  apply firstVeluSumGround E u.ker
  intro g P
  have act (V : WeierstrassCurve.Affine F) (x : Point (V.baseChange L)) (b : Bool) :
      g (affineCoords _ x b) = affineCoords _ (g • x) b := by
    cases x with
    | zero => exact map_zero g
    | some x y h => cases b <;> rfl
  have ev (x : Point (E.baseChange L)) (f : MvPolynomial Bool F) :
      g (aeval (affineCoords _ x) f) = aeval (affineCoords _ (g • x)) f := by
    have eq : g.toAlgHom.comp (aeval (affineCoords _ x)) =
        (aeval (affineCoords _ (g • x)) : MvPolynomial Bool F →ₐ[F] L) := by
      ext b
      simp only [AlgHom.comp_apply, aeval_X]
      exact act E x b
    exact DFunLike.congr_fun eq f
  have pre {R : Point (E.baseChange L) → Prop} (h : ∀ᶠ x in cofinite, R x)
      (f : Point (E.baseChange L) → Point (E.baseChange L)) (hi : Function.Injective f) :
      ∀ᶠ x in cofinite, R (f x) :=
    eventually_cofinite.mpr ((eventually_cofinite.mp h).preimage hi.injOn)
  have hg : ∀ᶠ x in cofinite, u (g • x) = g • u x := by
    filter_upwards [rat, pre rat (fun x => g • x) (fun _ _ h => by
      simpa only [inv_smul_smul] using congrArg (fun y => g⁻¹ • y) h)] with x h k
    have coords (b : Bool) : affineCoords _ (u (g • x)) b = affineCoords _ (g • u x) b := by
      rw [← act T, (h.2 b).2, map_div₀, ev, ev, (k.2 b).2]
    have hn : g • u x ≠ 0 := by
      intro he
      apply h.1
      simpa only [inv_smul_smul, smul_zero] using congrArg (fun y => g⁻¹ • y) he
    have kn := k.1
    generalize u (g • x) = v at kn coords ⊢
    generalize g • u x = w at hn coords ⊢
    cases v with
    | zero => exact (kn rfl).elim
    | some a b h₁ =>
      cases w with
      | zero => exact (hn rfl).elim
      | some c d h₂ =>
        have hx : a = c := coords false
        have hy : b = d := coords true
        subst c
        subst d
        rfl
  obtain ⟨x,h,k⟩ := (hg.and (pre hg (fun x => P.val + x)
    (fun _ _ he => add_left_cancel he))).exists
  have hp : u P.val = 0 := P.property
  rw [smul_add, map_add, map_add, hp, zero_add, ← h] at k
  change u (g • P.val) = 0
  exact add_right_cancel (k.trans (zero_add _).symm)

#print axioms firstVeluKernelGround
end Q484.Crystal.NeroFirstCopy
