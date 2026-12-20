import Q484.CrystalFull.Deuring72VeluPoints
import Q484.CrystalFull.JetSectionCoords

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine
set_option maxHeartbeats 1600000

theorem deuring72_velu_integral {R K L : Type} [CommRing R] [Field K] [DecidableEq K]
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
    (H : AddSubgroup E.toAffine.Point) (f : H ≃+ φ.ker) (hf : ∀ x, (f x).val = r x.val) :
    ∃ a b c d e : L, a ≠ 0 ∧ c ≠ 0 ∧ c^2 = a^3 ∧
      ∀ P : E.toAffine.Point, φ (r P) ≠ 0 → ∃ X Y : R,
        i X = (∑ j : Multiplicative φ.ker, affineCoords E.toAffine (P + (f.symm j.toAdd).val) false) ∧
        i Y = (∑ j : Multiplicative φ.ker, affineCoords E.toAffine (P + (f.symm j.toAdd).val) true) ∧
        π X = a * affineCoords W.toAffine (φ (r P)) false + b ∧
        π Y = c * affineCoords W.toAffine (φ (r P)) true +
          d * affineCoords W.toAffine (φ (r P)) false + e := by
  obtain ⟨a,b,c,d,e,ha,hc,he,h⟩ := deuring72_velu_points A B φ pull ev degree
  refine ⟨a,b,c,d,e,ha,hc,he,?_⟩
  intro P hp
  have red (j : Multiplicative φ.ker) :
      r (P + (f.symm j.toAdd).val) = r P + j.toAdd.val := by
    rw [map_add,← hf, f.apply_symm_apply]
  have nz (j : Multiplicative φ.ker) : r (P + (f.symm j.toAdd).val) ≠ 0 := by
    rw [red]
    intro hz
    apply hp
    simpa only [map_add,show φ j.toAdd.val = 0 from j.toAdd.property,add_zero,map_zero]
      using congrArg φ hz
  choose x y hx hy hxr hyr using fun j => jetSection_coords i π E V r hr _ (nz j)
  refine ⟨∑ j, x j,∑ j, y j,?_,?_,?_,?_⟩
  · simp only [map_sum,hx]
  · simp only [map_sum,hy]
  · simp only [map_sum,hxr,red]
    exact (h (r P) hp).1
  · simp only [map_sum,hyr,red]
    exact (h (r P) hp).2

#print axioms deuring72_velu_integral
end Q484.CrystalFull
