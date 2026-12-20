import Q484.CrystalFull.TransportSourcePair
namespace Q484.Crystal
open Filter
universe u
variable {R K : Type u} [CommRing R] [Field K] {p r : ℕ} [Fact p.Prime]
  [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
  {A B W : WeierstrassCurve.Affine R} [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
set_option maxHeartbeats 2800000
theorem transport_source_bridge
    (k : TraceFrobRelated p r W W) (hu : ¬ IsUnit (p:R)) (ι : R →+* K)
    (U : Matrix (Fin 2) (Fin 2) K) (inv : U * (k.matrix hu).map ι = 1)
    (n : ℕ) (a : TraceFrobRelated p (r*n) A W) (b : TraceFrobRelated p (r*n) B W)
    (ha : IsUnit ((a.matrix hu).map ι))
    (x y : K) (C : Matrix (Fin 2) (Fin 2) K) (cu : IsUnit C)
    (h : (a.matrix hu).map ι * traceGauge (-x) * C = (b.matrix hu).map ι * traceGauge (-y))
    (X Y : Matrix (Fin 2) (Fin 2) R)
    (event : ∀ᶠ m : ℕ in atTop, ∀ j : ℕ,
      let π := Ideal.Quotient.mk (J^(j+1))
      ∃ Z : Matrix (Fin 2) (Fin 2) (R ⧸ J^(j+1)),
        (∀ P : TraceFrobAction (traceTransportPadicPD p (R ⧸ J^(j+1))) (p^(j+1))
           (A.map π) (W.map π) (p^(r*m)), TransportLiftDiagram P (X.map π) Z) ∧
        (∀ P : TraceFrobAction (traceTransportPadicPD p (R ⧸ J^(j+1))) (p^(j+1))
           (B.map π) (W.map π) (p^(r*m)), TransportLiftDiagram P (Y.map π) Z)) :
    C⁻¹ * (traceGauge x * X.map ι * traceGauge (-x)) * C =
      traceGauge y * Y.map ι * traceGauge (-y) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 event
  obtain ⟨a',ea⟩ := transport_stable_add k hu ι U inv n m a
  obtain ⟨b',eb⟩ := transport_stable_add k hu ι U inv n m b
  have u : IsUnit U := isUnit_of_mul_isUnit_left (show IsUnit (U * (k.matrix hu).map ι)
    from by rw [inv]; exact isUnit_one)
  have ua : IsUnit ((a'.matrix hu).map ι) := isUnit_of_mul_isUnit_right
    (show IsUnit (U^(n+m) * (a'.matrix hu).map ι) from ea.symm ▸ (u.pow n).mul ha)
  refine transport_source_pair (p:=p) ι _ ((b'.matrix hu)) X Y ua ?_ x y C cu ?_
  · intro j
    obtain ⟨Z,hx,hy⟩ := hm (n+m) (by omega) j
    exact ⟨Z,transport_source_square a' hu X j Z hx,transport_source_square b' hu Y j Z hy⟩
  · apply (u.pow (n+m)).mul_left_cancel
    simp only [← mul_assoc,ea,eb]
    simpa only [mul_assoc] using congrArg (fun M => U^n * M) h
#print axioms transport_source_bridge
end Q484.Crystal
