import Q484.MixedSlots.FirstPeriodVeluSmooth
import Q484.MixedSlots.FirstPeriodVeluEquation
import Q484.MixedSlots.FirstPeriodVeluReindex
import Q484.Crystal.TraceSurjective
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.MixedSlots Q484.Crystal WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 1600000

theorem firstVeluActualGood {R K L : Type} [CommRing R] [Field K] [DecidableEq K]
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
    (H : AddSubgroup E.toAffine.Point) (f : H ≃+ φ.ker) (hf : ∀ x, (f x).val = r x.val)
    [Fintype H] [DecidableEq H]
    (hi : Function.Injective i) (sur : Function.Surjective r)
    (M : WeierstrassCurve R) (G : WeierstrassCurve K) (T : WeierstrassCurve L)
    (hg : M.map i = G) (ht : M.map π = T)
    (X₀ : R) (hx₀ : i X₀ = ∑ h ∈ Finset.univ.erase (0:H), affineCoords E.toAffine h.val false)
    (eq : ∀ P : E.toAffine.Point, P ∉ H →
      G.toAffine.Equation ((∑ h : H, affineCoords E.toAffine (P+h.val) false) - i X₀)
        (∑ h : H, affineCoords E.toAffine (P+h.val) true)) :
    T.IsElliptic ∧ ∃ v : VariableChange L, v • T = W := by
  obtain ⟨v,hv⟩ := deuring72_velu_long22 i π E V W r hr A B φ pull ev degree H f hf X₀ 0
  have cover : ∀ U : W.toAffine.Point, U ≠ 0 → ∃ x y, T.toAffine.Equation x y ∧
      traceChangeX v x = affineCoords W.toAffine U false ∧
      traceChangeY v x y = affineCoords W.toAffine U true := by
    intro U hu
    obtain ⟨P,hP⟩ := ((trace_surjective A B φ pull ev).comp sur) U
    change φ (r P) = U at hP
    subst U
    have out : P ∉ H := by
      intro hp
      apply hu
      rw [← show (f ⟨P,hp⟩).val = r P from hf ⟨P,hp⟩]
      exact (f ⟨P,hp⟩).property
    obtain ⟨x,y,hx,hy,tx,ty⟩ := hv P hu
    rw [map_zero,sub_zero] at hy
    refine ⟨π x,π y,firstPeriodVeluEquation i π hi M G T hg ht _ _ (eq P out) x y ?_ ?_,tx,ty⟩
    · exact hx.trans (congrArg (fun z => z - i X₀)
        (firstPeriodVeluReindex f P (fun z => affineCoords E.toAffine z false)))
    · exact hy.trans (firstPeriodVeluReindex f P (fun z => affineCoords E.toAffine z true))
  obtain ⟨good,model⟩ := firstPeriodVeluSmoothAt W T v cover
  exact ⟨good,v,model⟩

#print axioms firstVeluActualGood
end Q484.Crystal.NeroFirstCopy
