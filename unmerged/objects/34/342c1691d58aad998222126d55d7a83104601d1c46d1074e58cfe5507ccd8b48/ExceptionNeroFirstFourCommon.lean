import Q484.Crystal.ExceptionNeroFirstFourSame
namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
universe u
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true

theorem firstFourCommon {O k : Type u} [CommRing O] [Field k] [Algebra O k]
    {ι : Type*} (A : ι → WeierstrassCurve.Affine O)
    (b : ∀ a, pdInfinityRing (A a)) (e d : ∀ a, (A a).CoordinateRing)
    (Y : WeierstrassCurve.Affine k) (B : pdInfinityRing Y) (E D : Y.CoordinateRing)
    (same : ∀ a, (A a).map (algebraMap O k) = Y)
    (hb : ∀ a, HEq ((traceCurveExtension (A a) k).infinity (b a)) B)
    (he : ∀ a, HEq ((traceCurveExtension (A a) k).affine (e a)) E)
    (hd : ∀ a, HEq ((traceCurveExtension (A a) k).affine (d a)) D) :
    ∃ v : Fin 4 → MvPolynomial (Fin 2) k, ∀ a,
      let W := (A a).map (algebraMap O k)
      eval₂ (algebraMap k (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] (v 0) = traceFrobZ W ∧
      eval₂ (algebraMap k (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] (v 1) =
        (traceCurveExtension (A a) k).infinity (b a) ∧
      eval₂ (algebraMap k W.CoordinateRing) ![traceFrobX W,traceFrobY W] (v 2) =
        traceFrobY W * (traceCurveExtension (A a) k).affine (e a) ∧
      eval₂ (algebraMap k W.CoordinateRing) ![traceFrobX W,traceFrobY W] (v 3) =
        (traceCurveExtension (A a) k).affine (d a) := by
  obtain ⟨p₀,h₀⟩ := transport_plane_infinity Y (traceFrobZ Y)
  obtain ⟨p₁,h₁⟩ := transport_plane_infinity Y B
  obtain ⟨p₂,h₂⟩ := transport_plane_affine Y (traceFrobY Y * E)
  obtain ⟨p₃,h₃⟩ := transport_plane_affine Y D
  have aux (W : WeierstrassCurve.Affine k) (x : pdInfinityRing W) (y z : W.CoordinateRing)
      (hw : W = Y) (bx : HEq x B) (ey : HEq y E) (dz : HEq z D) :
      eval₂ (algebraMap k (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] p₀ = traceFrobZ W ∧
      eval₂ (algebraMap k (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] p₁ = x ∧
      eval₂ (algebraMap k W.CoordinateRing) ![traceFrobX W,traceFrobY W] p₂ = traceFrobY W * y ∧
      eval₂ (algebraMap k W.CoordinateRing) ![traceFrobX W,traceFrobY W] p₃ = z := by
    subst W
    rw [eq_of_heq bx,eq_of_heq ey,eq_of_heq dz]
    exact ⟨h₀,h₁,h₂,h₃⟩
  refine ⟨![p₀,p₁,p₂,p₃],?_⟩
  intro a
  exact aux _ _ _ _ (same a) (hb a) (he a) (hd a)

#print axioms firstFourCommon
end Q484.Crystal.NeroFirstCopy
