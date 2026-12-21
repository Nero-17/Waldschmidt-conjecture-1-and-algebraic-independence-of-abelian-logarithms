import Q484.CrystalFull.TransportArrowNatural
import Q484.CrystalFull.TransportFrobCommute37

namespace Q484.Crystal
open Filter
variable {R K : Type*} [CommRing R] [Field K] {p r : ℕ} [Fact p.Prime]
  [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
  {A B W : WeierstrassCurve.Affine R}
  [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]
set_option maxHeartbeats 2900000

theorem transport_arrow_frob37 (hv : ¬ IsUnit (p:R)) (ι : R →+* K)
    (x : TraceFrobRelated p r A A) (y : TraceFrobRelated p r B B)
    (w : TraceFrobRelated p r W W) (S : Matrix (Fin 2) (Fin 2) K)
    (a b : K) (hs : IsUnit S)
    (src : ∀ᶠ m : ℕ in atTop, ∃ l : TraceFrobRelated p (r*m) A W,
      ∃ j : TraceFrobRelated p (r*m) B W, IsUnit ((l.matrix hv).map ι) ∧
      (l.matrix hv).map ι * traceGauge (-a) * S⁻¹ = (j.matrix hv).map ι * traceGauge (-b)) :
    (traceGauge a * (x.matrix hv).map ι * traceGauge (-a)) * S⁻¹ =
      S⁻¹ * (traceGauge b * (y.matrix hv).map ι * traceGauge (-b)) := by
  obtain ⟨m,l,j,hl,el⟩ := src.exists
  have ml (M N : Matrix (Fin 2) (Fin 2) R) :
      (M * N).map ι = M.map ι * N.map ι := by
    ext i k
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  have sq : (j.matrix hv).map ι * (y.matrix hv).map ι =
      (l.matrix hv).map ι * (x.matrix hv).map ι * ((l.matrix hv).map ι)⁻¹ *
        (j.matrix hv).map ι := by
    rw [← ml, ← transportFrobCommute37 hv y w j, ← ml, ← transportFrobCommute37 hv x w l,
      ml, ml, mul_assoc ((w.matrix hv).map ι) ((l.matrix hv).map ι),
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hl), mul_one]
  have h := transport_arrow_short _ _ _ _ _ _ S S a b a b hl hl hs hs el el sq
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hs
  apply hs.mul_left_cancel
  rw [← mul_assoc, ← h, mul_assoc _ S S⁻¹, Matrix.mul_nonsing_inv _ hd, mul_one,
      ← mul_assoc S S⁻¹, Matrix.mul_nonsing_inv _ hd, one_mul]

#print axioms transport_arrow_frob37
end Q484.Crystal
