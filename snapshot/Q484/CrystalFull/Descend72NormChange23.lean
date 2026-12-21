import Q484.CrystalFull.Descend72NormElliptic23
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange

namespace Q484.CrystalFull
open WeierstrassCurve IsLocalRing

theorem descend72NormChange23 {R k : Type*} [CommRing R] [IsLocalRing R] [Field k]
    (a : Fin 6 → R) (φ : ResidueField R →+* k)
    (W : WeierstrassCurve k) [W.IsElliptic] (C : VariableChange k)
    (change : (descend72NormCurveN7 (residue R ∘ a)).map φ = C • W) :
    ((descend72NormCurveN7 a).map (residue R)).map φ = C • W ∧
      C⁻¹ • ((descend72NormCurveN7 a).map (residue R)).map φ = W ∧
      (descend72NormCurveN7 a).IsElliptic := by
  have hd : (descend72NormCurveN7 (residue R ∘ a)).Δ ≠ 0 := by
    intro hz
    have h := congrArg φ hz
    rw [map_zero, ← map_Δ, change] at h
    exact (C • W).isUnit_Δ.ne_zero h
  obtain ⟨red, ell⟩ := descend72NormElliptic23 a hd
  rw [red, change]
  exact ⟨rfl, inv_smul_smul C W, ell⟩

#print axioms descend72NormChange23
end Q484.CrystalFull
