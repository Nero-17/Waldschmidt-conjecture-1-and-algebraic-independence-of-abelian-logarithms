import Q484.Katz.ChartTransfer

namespace Q484.Katz
open Q484.Crystal Filter

variable {K : Type} [NormedField K] [DecidableEq K] (W : WeierstrassCurve K)
    (M : Type*) (eval : M → W.toAffine.Point → W.toAffine.Point)

/-- Extend a morphism from a nonempty principal open of the affine curve.
The two compositions describe its graph on points of the open. -/
def principalExtension : Prop :=
  ∀ q : MvPolynomial Bool K,
    (∃ x ∈ affineOpen W.toAffine, MvPolynomial.eval (affineCoords W.toAffine x) q ≠ 0) →
    let S := Localization.Away (planeProjection W q)
    let f := algebraMap (planeCoordinateRing W) S
    ∀ g : planeCoordinateRing W →+* S,
      (∀ r : K, g (planeProjection W (MvPolynomial.C r)) =
        f (planeProjection W (MvPolynomial.C r))) →
      ∃ m : M, ∀ (x y : W.toAffine.Point) (hx : x ∈ affineOpen W.toAffine)
        (hy : y ∈ affineOpen W.toAffine) (v : S →+* K),
        v.comp f = graph_point_eval W x hx → v.comp g = graph_point_eval W y hy →
        eval m x = y

theorem entry76_extend [Infinite K] [IsAlgClosed K] [W.IsElliptic]
    (ext : principalExtension W M eval)
    (F : AddMonoid.End W.toAffine.Point) (D : Set W.toAffine.Point)
    (hd : Dᶜ.Finite) (hr : regularOn W F D) :
    ∃ m : M, ∀ x ∈ D, eval m x = F x := by
  letI : Infinite W.toAffine.Point := infinite_affine_points W.toAffine
  have good : ∀ᶠ x in cofinite, x ∈ D := hd
  obtain ⟨a,ha⟩ := good.exists
  obtain ⟨q,g,hc,hg⟩ := hr
  obtain ⟨hx,_,v,hv,_⟩ := hg a ha
  have hn : graph_point_eval W a hx (planeProjection W q) ≠ 0 := by
    rw [← hv]
    exact ((IsLocalization.Away.algebraMap_isUnit (planeProjection W q)
      (S := Localization.Away (planeProjection W q))).map v).ne_zero
  obtain ⟨m,hm⟩ := ext q ⟨a,hx,hn⟩ g hc
  refine ⟨m,fun x h => ?_⟩
  obtain ⟨hx,hy,w,hw,hw'⟩ := hg x h
  exact hm x (F x) hx hy w hw hw'

#print axioms entry76_extend
end Q484.Katz
