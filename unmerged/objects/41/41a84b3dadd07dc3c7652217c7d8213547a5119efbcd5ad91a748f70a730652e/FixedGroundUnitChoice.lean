import Q484.HeightFull.GoodFixedKer
open Q484.HeightFull
open Filter
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Mixed
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency true
open Q484.ChartPhysical Q484.FourierCut

open Q484.OneEquation Q484.TraceComplex Q484.OnePlaceFull Q484.ExtensionsFull
open scoped NumberField

open Q484.Local Q484.Crystal Q484.Division NumberField IsDedekindDomain
open ComplexFactor MarkedProjection
open Q484.AddSection Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjectionData
open WeierstrassCurve.Affine SigmaPeriods
attribute [local instance] sectionAlgebra
set_option autoImplicit false
theorem fixedGroundUnitChoice {I : Type} [LinearOrder I] [Fintype I]
    {L : Type} [Field L] {G₀ B₀ : Over (Spec (CommRingCat.of L))}
    [GrpObj G₀] [IsCommMonObj G₀] [GrpObj B₀] [IsCommMonObj B₀]
    (T₀ : ∀ i : I, upperMarks i → Over (Spec (CommRingCat.of L))) [∀ i j, GrpObj (T₀ i j)] [∀ i j, IsCommMonObj (T₀ i j)]
    (toBase : ∀ i j, T₀ i j ⟶ B₀) [∀ i j, IsMonHom (toBase i j)]
    (lT : ∀ i j, G₀ ⟶ T₀ i j) [∀ i j, IsMonHom (lT i j)]
    (Rstar : schemePoints G₀ (Over.mk (𝟙 (Spec (.of L)))))
    (incT : ∀ i j, IntegralTorus.schemeTorus L Unit ⟶ T₀ i j)
    (baseMap : I → (G₀ ⟶ B₀))
    (proj : ∀ i j, lT i j ≫ toBase i j = baseMap i)
    (Op : ∀ i : I, upperMarks i → Over (Spec (CommRingCat.of L))) (incl : ∀ i j, Op i j ⟶ B₀)
    (secT : ∀ i j, Op i j ⟶ T₀ i j)
    (P : ∀ i : I, upperMarks i → schemePoints B₀ (Over.mk (𝟙 (Spec (.of L)))))
    (κK : ∀ i j, (markedGroundMap (toBase i j)).ker ≃+ Additive Lˣ)
    (hiK : ∀ i j a, ((κK i j).symm a).val.toMul = IntegralTorus.unitSections L Unit (fun _ => a) ≫ incT i j)
    (secK : ∀ i j, schemePoints B₀ (Over.mk (𝟙 (Spec (.of L)))) →
      schemePoints (T₀ i j) (Over.mk (𝟙 (Spec (.of L)))))
    (hsK : ∀ i j a, markedGroundMap (toBase i j) (secK i j a) = a)
    (chartK : ∀ i j b, b ≠ 0 → b ≠ P i j → b ≠ -P i j →
      ∃ v : Over.mk (𝟙 (Spec (.of L))) ⟶ Op i j, v ≫ incl i j = b.toMul ∧ v ≫ secT i j = (secK i j b).toMul)
    (good : ∀ i, let b : schemePoints B₀ (Over.mk (𝟙 (Spec (.of L)))) := Additive.ofMul (Rstar.toMul ≫ baseMap i)
      b ≠ 0 ∧ ∀ j, b ≠ P i j ∧ b ≠ -P i j) :
    ∃ units : ∀ i : I, upperMarks i → Lˣ,
    ∀ i j, ∃ v : Over.mk (𝟙 (Spec (CommRingCat.of L))) ⟶ Op i j,
      v ≫ incl i j = Rstar.toMul ≫ baseMap i ∧
      ((Additive.ofMul (Rstar.toMul ≫ lT i j) : schemePoints (T₀ i j) (Over.mk (𝟙 (Spec (CommRingCat.of L))))) -
        Additive.ofMul (v ≫ secT i j)).toMul =
        IntegralTorus.unitSections L Unit (fun _ => Additive.ofMul (units i j)) ≫ incT i j := by
  let b (i : I) : schemePoints B₀ (Over.mk (𝟙 (Spec (.of L)))) := Additive.ofMul (Rstar.toMul ≫ baseMap i)
  let a (i : I) (j : upperMarks i) : (markedGroundMap (toBase i j)).ker :=
    ⟨markedGroundMap (lT i j) Rstar - secK i j (b i), by
      change markedGroundMap (toBase i j) _ = 0
      rw [map_sub, hsK, sub_eq_zero]
      change Additive.ofMul ((Rstar.toMul ≫ lT i j) ≫ toBase i j) = _
      rw [Category.assoc, proj]
      rfl⟩
  refine ⟨fun i j => (κK i j (a i j)).toMul, ?_⟩
  intro i j
  obtain ⟨v,hv,hs⟩ := chartK i j (b i) (good i).1 ((good i).2 j).1 ((good i).2 j).2
  refine ⟨v,hv,?_⟩
  rw [hs]
  exact ((congrArg (fun x : (markedGroundMap (toBase i j)).ker => x.val.toMul)
    ((κK i j).symm_apply_apply (a i j))).symm.trans (hiK i j _)
#print axioms fixedGroundUnitChoice
end Q484.Height
