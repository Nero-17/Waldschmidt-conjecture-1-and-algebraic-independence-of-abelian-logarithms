import Q484.CrystalFull.TransportIntegralReductionInject
namespace Q484.Crystal
open MvPolynomial
universe u
set_option maxHeartbeats 3600000
theorem integral_reduce_local {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L]
    (W : WeierstrassCurve.Affine k) (V : WeierstrassCurve.Affine K)
    (eq : W.map (algebraMap k K) = V)
    (f : pdAffineIntersection V →ₐ[K] L) (hf : Function.Injective f)
    {U₁ V₁ X Y : Type u} [CommRing U₁] [CommRing V₁] [CommRing X] [CommRing Y]
    [Algebra W.CoordinateRing U₁] [Algebra (pdInfinityRing W) V₁]
    [Algebra V.CoordinateRing X] [Algebra (pdInfinityRing V) Y]
    (d : W.CoordinateRing) (b : pdInfinityRing W) (d' : V.CoordinateRing) (b' : pdInfinityRing V)
    [IsLocalization.Away d U₁] [IsLocalization.Away b V₁]
    [IsLocalization.Away d' X] [IsLocalization.Away b' Y]
    (hd : (traceCurveExtension W K).affine d ≍ d') (hb : (traceCurveExtension W K).infinity b ≍ b')
    [Algebra K X] [Algebra K Y] (F : X →ₐ[K] L) (G : Y →ₐ[K] L)
    (ef : ∀ x, F (algebraMap V.CoordinateRing X x) = f (algebraMap V.CoordinateRing (pdAffineIntersection V) x))
    (eg : ∀ x, G (algebraMap (pdInfinityRing V) Y x) = f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) x)) :
    ∃ (i : U₁ →+* X) (j : V₁ →+* Y), Function.Injective i ∧ Function.Injective j ∧
      (∀ P : MvPolynomial (Fin 2) k,
        i (algebraMap W.CoordinateRing U₁ (eval₂Hom (algebraMap k W.CoordinateRing) ![traceFrobX W,traceFrobY W] P)) =
        algebraMap V.CoordinateRing X (eval₂Hom (algebraMap K V.CoordinateRing) ![traceFrobX V,traceFrobY V] (MvPolynomial.map (algebraMap k K) P))) ∧
      (∀ P : MvPolynomial (Fin 2) k,
        j (algebraMap (pdInfinityRing W) V₁ (eval₂Hom (algebraMap k (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] P)) =
        algebraMap (pdInfinityRing V) Y (eval₂Hom (algebraMap K (pdInfinityRing V)) ![traceFrobT V,traceFrobZ V] (MvPolynomial.map (algebraMap k K) P))) := by
  subst V
  obtain ⟨af,inf⟩ := integral_reduce_pair W f hf
  obtain ⟨a,z⟩ := transport_vertical_both _ f hf
  obtain ⟨i,ei⟩ := integral_reduction_map (U:=U₁) (V:=X) (traceCurveExtension W K).affine.toRingHom d d' (eq_of_heq hd)
  obtain ⟨j,ej⟩ := integral_reduction_map (U:=V₁) (V:=Y) (traceCurveExtension W K).infinity.toRingHom b b' (eq_of_heq hb)
  refine ⟨i,j,integral_reduce_inj d i ?_,integral_reduce_inj b j ?_,?_,?_⟩
  · intro x y h
    rw [RingHom.comp_apply,RingHom.comp_apply,ei,ei] at h
    exact af (a ((ef _).symm.trans ((congrArg F h).trans (ef _))))
  · intro x y h
    rw [RingHom.comp_apply,RingHom.comp_apply,ej,ej] at h
    exact inf (z ((eg _).symm.trans ((congrArg G h).trans (eg _))))
  · intro P
    rw [ei]
    exact congrArg (algebraMap _ X) (transport_plane_affine_base K W P)
  · intro P
    rw [ej]
    exact congrArg (algebraMap _ Y) (transport_plane_infinity_base K W P)
#print axioms integral_reduce_local
end Q484.Crystal
