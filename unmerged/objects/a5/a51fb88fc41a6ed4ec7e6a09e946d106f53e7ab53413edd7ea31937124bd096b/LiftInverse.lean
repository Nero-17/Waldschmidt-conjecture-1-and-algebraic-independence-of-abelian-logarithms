import Q484.CrystalFull.NormalForm
import Q484.Crystal.TraceLinearEquiv
import Q484.Crystal.TraceNoTwoTorsion

namespace Q484.CrystalFull
open Q484.Crystal Filter Polynomial

/-- In every characteristic, a triangular affine formula defining a
bijective group homomorphism has a triangular affine inverse. -/
theorem inverse_linear_marking {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k]
    {V W : WeierstrassCurve.Affine k} [V.IsElliptic] [W.IsElliptic]
    (e : V.Point ≃+ W.Point) (he : traceLinearCoords e) : traceLinearCoords e.symm := by
  haveI : Infinite W.Point := infinite_affine_points W
  obtain ⟨a,b,c,d,t,h⟩ := he
  have ne (x : W.Point) (hx : x ≠ 0) : e.symm x ≠ 0 :=
    fun hz => hx (e.symm.injective (hz.trans (map_zero _).symm))
  have ha : a ≠ 0 := by
    obtain ⟨x,hx,hn,_⟩ := (trace_no_two_torsion W b).exists
    intro hz
    have eq := (h _ (ne x hx)).1
    rw [e.apply_symm_apply,hz,zero_mul,zero_add] at eq
    exact hn eq
  have hc : c ≠ 0 := by
    intro hz
    let P : k[X] := -(C d * (X - C b) + C (a*t))
    have nz : (C a).map (RingHom.id k) ≠ 0 := by simp [ha]
    obtain ⟨x,hx,hn⟩ := ((show ∀ᶠ x in cofinite, x ∈ affineOpen W from affineOpen_finite W).and
      (planeCode_eventually (RingHom.id k) W P (C a) (.inr nz))).exists
    obtain ⟨h1,h2⟩ := h _ (ne x hx)
    rw [e.apply_symm_apply] at h1 h2
    apply hn
    rw [eval_planeCode]
    simp only [Polynomial.map_id,P,eval_neg,eval_add,eval_mul,eval_sub,eval_C,eval_X,h1,h2,hz]
    ring
  refine ⟨1/a,-b/a,1/c,-d/(a*c),(d*b-a*t)/(a*c),fun x hx => ?_⟩
  obtain ⟨h1,h2⟩ := h _ (ne x hx)
  rw [e.apply_symm_apply] at h1 h2
  rw [h1,h2]
  constructor <;> field_simp <;> ring

end Q484.CrystalFull
