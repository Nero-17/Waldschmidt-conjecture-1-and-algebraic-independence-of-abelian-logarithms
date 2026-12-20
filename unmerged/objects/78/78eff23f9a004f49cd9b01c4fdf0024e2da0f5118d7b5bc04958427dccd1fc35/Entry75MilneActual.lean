import Q484.SingleCrystal.WindowWeil
namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 1200000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {W : WeierstrassCurve.Affine K} (d : CurveBetti W L)

noncomputable def entry75MilnePair (N : ℕ) (hn : N ≠ 0)
    (r : killedBy N (Additive Lˣ) ≃+ ZMod N) :
    killedBy N (Point (W.baseChange L)) →+
      (killedBy N (Point (W.baseChange L)) →+ killedBy N (Additive Lˣ)) := by
  let b := d.basis N hn
  refine { toFun := fun x => {
             toFun := fun y => r.symm ((b x).1*(b y).2 - (b x).2*(b y).1)
             map_zero' := by simp
             map_add' := by
               intro y z
               rw [← map_add]
               congr 1
               simp
               <;> ring }
           map_zero' := ?_, map_add' := ?_ }
  · ext x
    simp
  · intro x y
    apply AddMonoidHom.ext
    intro z
    change r.symm ((b (x+y)).1*(b z).2 - (b (x+y)).2*(b z).1) =
      r.symm ((b x).1*(b z).2 - (b x).2*(b z).1) +
      r.symm ((b y).1*(b z).2 - (b y).2*(b z).1)
    rw [← map_add]
    congr 1
    simp
    <;> ring

noncomputable def entry75MilneActual
    (r : ∀ N : ℕ, N ≠ 0 → killedBy N (Additive Lˣ) ≃+ ZMod N)
    (det : ∀ N hn (g : L ≃ₐ[K] L), (d.finiteMatrix N hn g).det =
      r N hn (rootTranslate N g ((r N hn).symm 1))) : WindowWeil W L where
  e N hn := entry75MilnePair d N hn (r N hn)
  alt := by
    intro N hn x
    simp [entry75MilnePair,mul_comm]
  onto := by
    intro N hn z
    exact ⟨(d.basis N hn).symm (1,0), (d.basis N hn).symm (0,r N hn z),
      by simp [entry75MilnePair]⟩
  equiv := by
    intro N hn g x y
    let b := d.basis N hn
    let s := r N hn
    let f := (s.toAddMonoidHom.comp ((rootTranslate N g).comp s.symm.toAddMonoidHom)).toZModLinearMap N
    have hf (z : ZMod N) : s (rootTranslate N g (s.symm z)) = z * (d.finiteMatrix N hn g).det := by
      rw [det N hn g]
      change f z = z * f 1
      simpa only [smul_eq_mul,mul_one] using f.map_smul z 1
    apply s.injective
    change s (rootTranslate N g (s.symm ((b x).1*(b y).2 - (b x).2*(b y).1))) =
      s (s.symm ((b (torsionTranslate N g x)).1*(b (torsionTranslate N g y)).2 -
        (b (torsionTranslate N g x)).2*(b (torsionTranslate N g y)).1))
    rw [hf,s.apply_symm_apply,mul_comm]
    have h := congrArg Matrix.det (d.finiteAction N hn g !![(b x).1,(b y).1;(b x).2,(b y).2])
    rw [Matrix.det_mul] at h
    simpa [Matrix.det_fin_two,pureBlock,pureColumn,b,mul_comm] using h.symm

#print axioms entry75MilneActual

noncomputable def entry75MilneReference [CharZero L] [IsAlgClosed L]
    {W₀ : WeierstrassCurve.Affine K} (d₀ : CurveBetti W₀ L)
    (weilA : WindowWeil W L)
    (same : ∀ N hn (g : L ≃ₐ[K] L),
      (d₀.finiteMatrix N hn g).det = (d.finiteMatrix N hn g).det) : WindowWeil W₀ L := by
  let r : ∀ N : ℕ, N ≠ 0 → killedBy N (Additive Lˣ) ≃+ ZMod N :=
    fun N hn => by
      letI : NeZero N := ⟨hn⟩
      exact rootBasis N L
  exact entry75MilneActual d₀ r (fun N hn g =>
    (same N hn g).trans (d.finiteDet N hn (r N hn)
      (d.weilLevelOfPerfect hn (r N hn) (weilA.perfect d N hn)) g))

#print axioms entry75MilneReference
end Q484.JointCrystal
