import Q484.SingleCrystal.ChainSigmaSectionTower
import Q484.SingleCrystal.WindowBettiPeriod
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.HeightGrid Q484.Geometry Q484.Readout WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {K M L : Type} [Field K] [Field M] [Field L] [Algebra K M] [Algebra K L]
  [Algebra M L] [IsScalarTower K M L] [Algebra L ℂ] [Algebra M ℂ] [IsScalarTower M L ℂ]
  [DecidableEq M] [DecidableEq L] (W : WeierstrassCurve.Affine K)
  {A B T V : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup T] [AddCommGroup V]
theorem chainSigmaSectionBetti (d : CurveBetti W L)
    {S : ℂ → ℂ} {quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S d.Λ quasi)
    (φ : A →+ Point (W.baseChange M)) (b : B →+ Point (W.baseChange L))
    (p : T →+ A) (κ : p.ker ≃+ Additive Mˣ) (s : A → T) (hs : ∀ a, p (s a) = a)
    (P : V →+ B) (k : P.ker ≃+ Additive Lˣ) (r : B → V) (hr : ∀ a, P (r a) = a)
    (e : A →+ B) (tr : T →+ V)
    (cast : ∀ a, Point.map (W' := W) (IsScalarTower.toAlgHom K M L) (φ a) = b (e a))
    (sec : ∀ a, tr (s a) = r (e a))
    (ker : ∀ a, tr (κ.symm (Additive.ofMul a)).val =
      (k.symm (Additive.ofMul (Units.map (algebraMap M L).toMonoidHom a))).val)
    (q : A) (Q : B) (mark : e q = Q) :
    let u := (bettiPointCast (bettiComplexEq W M L)).toAddMonoidHom.comp d.exp
    let log := fun a => Function.invFun u (complexPointEmbedding W M a)
    let Log := fun a => Function.invFun d.exp (complexPointEmbedding W L (b a))
    (∀ a c, algebraMap L ℂ ((k ⟨r a + r c - r (a+c), by
      change P _ = 0
      rw [map_sub,map_add,hr,hr,hr,sub_self]⟩).toMul : L) =
      sigmaMultiply S (Log a) (Log c) (Log Q)) →
    ∀ a c, algebraMap M ℂ ((κ ⟨s a + s c - s (a+c), by
      change p _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩).toMul : M) =
      sigmaMultiply S (log (φ a)) (log (φ c)) (log (φ q)) := by
  intro u log Log realize
  have onto : Function.Surjective u := (bettiPointCast (bettiComplexEq W M L)).surjective.comp d.hexp
  have comm (a : A) : d.exp (Log (e a)) = d.exp (log (φ a)) := by
    apply (bettiPointCast (bettiComplexEq W M L)).injective
    change bettiPointCast _ (d.exp (Function.invFun d.exp _)) = u (Function.invFun u _)
    rw [Function.rightInverse_invFun d.hexp, Function.rightInverse_invFun onto,
      ← cast a, bettiComplexPoint (M:=M) (L:=L)]
  exact chainSigmaSectionTower h d.exp d.exactness p κ s hs P k r hr e tr sec ker
    (fun a => log (φ a)) Log comm q Q (by rw [← mark]; exact comm q) realize
#print axioms chainSigmaSectionBetti
end
end Q484.JointCrystal
