import Q484.CrystalFull.LiftMarkingUnits

namespace Q484.CrystalFull
open Q484.Crystal Filter Polynomial IsLocalRing

set_option maxHeartbeats 1600000 in
theorem marking_leading_relation {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k]
    {V W : WeierstrassCurve.Affine k} [V.IsElliptic] [W.IsElliptic]
    (e : V.Point ≃+ W.Point) (a b c d t : k)
    (h : ∀ x : V.Point, x ≠ 0 →
      affineCoords W (e x) false = a * affineCoords V x false + b ∧
      affineCoords W (e x) true = c * affineCoords V x true + d * affineCoords V x false + t) :
    c^2 = a^3 := by
  haveI : Infinite V.Point := infinite_affine_points V
  by_contra ne
  let P : k[X] := C (c^2-a^3) * X^3 +
    (C (c^2*V.a₂+d^2+W.a₁*a*d-3*a^2*b-W.a₂*a^2)*X^2 +
     C (c^2*V.a₄+2*d*t+W.a₁*(a*t+b*d)+W.a₃*d-3*a*b^2-2*W.a₂*a*b-W.a₄*a)*X +
     C (c^2*V.a₆+t^2+(W.a₁*b+W.a₃)*t-b^3-W.a₂*b^2-W.a₄*b-W.a₆))
  let Q : k[X] := C (2*c*d+W.a₁*a*c-c^2*V.a₁)*X +
    C (2*c*t+(W.a₁*b+W.a₃)*c-c^2*V.a₃)
  have deg : P.natDegree = 3 := by
    unfold P
    compute_degree
    all_goals simpa using sub_ne_zero.mpr ne
  have nz : P.map (RingHom.id k) ≠ 0 := by
    rw [Polynomial.map_id]
    intro eq
    simp [eq] at deg
  obtain ⟨x,hx,hn⟩ := ((show ∀ᶠ x in cofinite, x ∈ affineOpen V from affineOpen_finite V).and
    (planeCode_eventually (RingHom.id k) V P Q (.inl nz))).exists
  have he : e x ≠ 0 := fun hz => hx (e.injective (hz.trans (map_zero _).symm))
  have hv := affineCoords_curve V x hx
  have hw := affineCoords_curve W (e x) he
  obtain ⟨h1,h2⟩ := h x hx
  rw [h1,h2] at hw
  apply hn
  rw [eval_planeCode]
  simp only [Polynomial.map_id,P,Q,affineLinear,affineCubic,eval_add,eval_mul,eval_pow,eval_C,eval_X] at hv hw ⊢
  linear_combination hw - c^2 * hv

end Q484.CrystalFull
