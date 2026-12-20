import Q484.CrystalFull.TransportIntegralReductionInject
namespace Q484.Crystal
open MvPolynomial
universe u
set_option maxHeartbeats 2000000
theorem transport_geo_lift {A X L : Type u} [CommRing A] [CommRing X] [Field L]
    [Algebra A X] (d : A) [IsLocalization.Away d X] (hd : d ≠ 0)
    (f : A →+* L) (hf : Function.Injective f) :
    ∃ i : X →+* L, Function.Injective i ∧ ∀ z, i (algebraMap A X z) = f z := by
  have h : IsUnit (f d) := isUnit_iff_ne_zero.mpr (fun z => hd (hf (z.trans (map_zero _).symm)))
  let i : X →+* L := IsLocalization.Away.lift d h
  have eq (z) : i (algebraMap A X z) = f z := IsLocalization.Away.lift_eq d h z
  refine ⟨i,integral_reduce_inj d i ?_,eq⟩
  intro a b e
  exact hf ((eq a).symm.trans (e.trans (eq b)))

theorem transport_geo_embed {κ k L : Type u} [Field κ] [Field k] [Field L] [Algebra κ k] [Algebra k L]
    (W : WeierstrassCurve.Affine κ) (V : WeierstrassCurve.Affine k) (eq : W.map (algebraMap κ k) = V)
    (f : pdAffineIntersection V →ₐ[k] L) (hf : Function.Injective f)
    {U₁ V₁ : Type u} [CommRing U₁] [CommRing V₁]
    [Algebra W.CoordinateRing U₁] [Algebra (pdInfinityRing W) V₁]
    (d : W.CoordinateRing) (b : pdInfinityRing W) [IsLocalization.Away d U₁] [IsLocalization.Away b V₁]
    (hd : d ≠ 0) (hb : b ≠ 0) :
    ∃ (i : U₁ →+* L) (j : V₁ →+* L), Function.Injective i ∧ Function.Injective j ∧
      (∀ P : MvPolynomial (Fin 2) κ, i (algebraMap W.CoordinateRing U₁ (eval₂Hom (algebraMap κ W.CoordinateRing)
        ![traceFrobX W,traceFrobY W] P)) = f (algebraMap V.CoordinateRing (pdAffineIntersection V)
        (eval₂Hom (algebraMap k V.CoordinateRing) ![traceFrobX V,traceFrobY V] (MvPolynomial.map (algebraMap κ k) P)))) ∧
      (∀ P : MvPolynomial (Fin 2) κ, j (algebraMap (pdInfinityRing W) V₁ (eval₂Hom (algebraMap κ (pdInfinityRing W))
        ![traceFrobT W,traceFrobZ W] P)) = f (algebraMap (pdInfinityRing V) (pdAffineIntersection V)
        (eval₂Hom (algebraMap k (pdInfinityRing V)) ![traceFrobT V,traceFrobZ V] (MvPolynomial.map (algebraMap κ k) P)))) := by
  subst V
  let V := W.map (algebraMap κ k)
  obtain ⟨x,y⟩ := integral_reduce_pair W f hf
  obtain ⟨a,z⟩ := transport_vertical_both V f hf
  obtain ⟨i,hi,ei⟩ := transport_geo_lift (X:=U₁) d hd
    ((f.toRingHom.comp (algebraMap V.CoordinateRing (pdAffineIntersection V))).comp
      (traceCurveExtension W k).affine.toRingHom) (a.comp x)
  obtain ⟨j,hj,ej⟩ := transport_geo_lift (X:=V₁) b hb
    ((f.toRingHom.comp (algebraMap (pdInfinityRing V) (pdAffineIntersection V))).comp
      (traceCurveExtension W k).infinity.toRingHom) (z.comp y)
  refine ⟨i,j,hi,hj,?_,?_⟩
  · intro P
    rw [ei]
    exact congrArg (fun a => f (algebraMap V.CoordinateRing (pdAffineIntersection V) a))
      (transport_plane_affine_base k W P)
  · intro P
    rw [ej]
    exact congrArg (fun a => f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) a))
      (transport_plane_infinity_base k W P)
#print axioms transport_geo_embed
end Q484.Crystal
