import Q484.HeightComplex.VectorChartData
import Q484.HeightFull.MarkedCurvePoints
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height.MarkedProjectionData
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem rankArchJointVec {L F I : Type} [Field L] [Field F] [Algebra L F] [CharZero F]
    {A : AbelianVariety L} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    {G : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G]
    (liftV : I → (G ⟶ E.total)) [∀ i, IsMonHom (liftV i)]
    (k : Fin E.degree) (c : L) (N : ℕ) {K : I → Type}
    (mark : ∀ i, K i → A.pointsOver F)
    {W : WeierstrassCurve.Affine F}
    (aff : A.pointsOver F →+ W.Point) (inj : Function.Injective aff)
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
        pivotRatios e 2 z hy = ![x,y,1]) :
    let Z := schemePoints G (Over.mk (fieldSpecMap L F))
    let p := AddMonoidHom.pi (fun i => mapFieldPoints (L:=F) (liftV i))
    ∃ vec : ZMod N → Z → (Bool → Fin 2 → A.pointsOver F) → (I ⊕ (Bool × Fin 2)) → F,
      ∀ r z Y, Good (fun i => E.project _ (p z i)) mark → (∀ a j, Y a j ≠ 0) →
      ∀ i, let x := chartVectorLifts E liftV (𝟙 A.variety) e s N z Y i
      ∃ hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
        vec r z Y i = vectorAt E x (sectionValueAt E e s 2 (E.project _ x) hy) k / algebraMap L F c := by
  intro Z p
  have chart (a : A.pointsOver F) (ha : a ≠ 0) :
      a.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2 := by
    cases h : aff a with
    | zero => exact False.elim ((map_ne_zero_iff aff inj).mpr ha h)
    | some x y hh => exact (compat a x y hh h).choose
  let value (x : E.ambientPoints F) :=
    if hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2 then
      vectorAt E x (sectionValueAt E e s 2 (E.project _ x) hy) k / algebraMap L F c
    else 0
  refine ⟨fun _ z Y i => value (chartVectorLifts E liftV (𝟙 A.variety) e s N z Y i),?_⟩
  intro r z Y good nz i x
  have hm : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2 := by
    unfold x
    cases i with
    | inl j => exact chart _ (good j).1
    | inr j =>
      have hpt : mapFieldPoints (𝟙 A.variety) (Y j.1 j.2) = Y j.1 j.2 := by
        apply Additive.toMul.injective
        exact Category.comp_id (Y j.1 j.2).toMul
      simp only [chartVectorLifts,Sum.elim_inr,hpt,chartLift_project E e s hs N _ (chart _ (nz j.1 j.2))]
      exact chart _ (nz j.1 j.2)
  exact ⟨hm,dif_pos hm⟩

#print axioms rankArchJointVec
end Q484.Height
