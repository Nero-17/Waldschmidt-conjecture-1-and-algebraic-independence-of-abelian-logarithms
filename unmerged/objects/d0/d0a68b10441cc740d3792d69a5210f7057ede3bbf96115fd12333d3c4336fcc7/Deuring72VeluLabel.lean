import Q484.CrystalFull.Deuring72VeluIntegral
import Q484.Crystal.ExceptionEtale
namespace Q484.CrystalFull
open Q484.Crystal Q484.Height WeierstrassCurve.Affine
set_option maxHeartbeats 1600000

theorem deuring72_velu_label {R K L : Type} [CommRing R] [Field K] [DecidableEq K]
    [Field L] [DecidableEq L] [Infinite L] [IsAlgClosed L]
    (i : R →+* K) (π : R →+* L) (E : WeierstrassCurve K) [E.IsElliptic]
    (V W : WeierstrassCurve L) [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.toAffine.FunctionField] [DecidableEq W.toAffine.FunctionField]
    (r : E.toAffine.Point →+ V.toAffine.Point) (hr : TracePointResidue i π E V r)
    (A : TraceAtlas V.toAffine) (B : TraceAtlas W.toAffine) (φ : V.toAffine.Point →+ W.toAffine.Point)
    [Fintype (Multiplicative φ.ker)] [Finite φ.ker]
    (pull : W.toAffine.FunctionField →ₐ[L] V.toAffine.FunctionField) (ev : tracePullEval A φ pull)
    (degree : letI := pull.toRingHom.toAlgebra;
      Module.finrank W.toAffine.FunctionField V.toAffine.FunctionField = Nat.card φ.ker)
    (label : killedBy 4900 E.toAffine.Point ≃+ killedBy 4900 V.toAffine.Point)
    (hlabel : ∀ P, (label P).val = r P.val)
    (kill : ∀ y : φ.ker, (4900 : ℕ) • y.val = 0) :
    ∃ H : AddSubgroup E.toAffine.Point,
      (∀ x, x ∈ H ↔ (4900 : ℕ) • x = 0 ∧ φ (r x) = 0) ∧
      ∃ f : H ≃+ φ.ker, (∀ x, (f x).val = r x.val) ∧
    ∃ a b c d e : L, a ≠ 0 ∧ c ≠ 0 ∧ c^2 = a^3 ∧
      ∀ P : E.toAffine.Point, φ (r P) ≠ 0 → ∃ X Y : R,
        i X = (∑ j : Multiplicative φ.ker, affineCoords E.toAffine (P + (f.symm j.toAdd).val) false) ∧
        i Y = (∑ j : Multiplicative φ.ker, affineCoords E.toAffine (P + (f.symm j.toAdd).val) true) ∧
        π X = a * affineCoords W.toAffine (φ (r P)) false + b ∧
        π Y = c * affineCoords W.toAffine (φ (r P)) true +
          d * affineCoords W.toAffine (φ (r P)) false + e := by
  obtain ⟨H,hH,f,hf⟩ := exception_etale_points r label hlabel φ kill
  exact ⟨H,hH,f,hf,deuring72_velu_integral i π E V W r hr A B φ pull ev degree H f hf⟩

#print axioms deuring72_velu_label
end Q484.CrystalFull
