import Q484.CrystalFull.ResiduePoint
import Q484.CrystalFull.TransportActualChange
import Q484.CrystalFull.LiftRationalDefinition

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull
variable {L L' : Type*} [Field L] [Field L'] [DecidableEq L] [DecidableEq L']
  (σ : L ≃+* L') (Y : WeierstrassCurve L) (Z : WeierstrassCurve L')


noncomputable def entry75ResiduePoints (he : Y.map σ.toRingHom = Z) : Y.toAffine.Point ≃+ Z.toAffine.Point := by
  subst Z
  exact point_conjugacy σ Y

theorem entry75ResidueGraph {k : Type*} [Field k] (i : k →+* L)
    (V : WeierstrassCurve k) (T : Bool × Bool → MvPolynomial Bool k)
    [Y.IsElliptic] [Z.IsElliptic] (a : AddMonoid.End Y.toAffine.Point)
    (hV : V.map i = Y) (graph : represents Y (MvPolynomial.map i ∘ T) a)
    (heq : Y.map σ.toRingHom = Z) :
    V.map (σ.toRingHom.comp i) = Z ∧
    ∃ c : AddMonoid.End Z.toAffine.Point,
      represents Z (MvPolynomial.map (σ.toRingHom.comp i) ∘ T) c ∧
      ∀ x, c (entry75ResiduePoints σ Y Z heq x) = entry75ResiduePoints σ Y Z heq (a x) := by
  subst Z
  obtain ⟨c,hc,comm⟩ := represents_conjugate_strong σ Y (MvPolynomial.map i ∘ T) a graph
  refine ⟨?_, c, ?_, comm⟩
  · rw [← WeierstrassCurve.map_map,hV]
  · simpa only [Function.comp_def,MvPolynomial.map_map] using hc

#print axioms entry75ResidueGraph
end Q484.JointCrystal
