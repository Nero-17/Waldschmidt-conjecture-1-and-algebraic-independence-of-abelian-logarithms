import Q484.HeightFull.ChosenTowerCoordActual
import Q484.Upper.Tower
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
open Q484.Crystal Q484.CrystalFull Q484.Main Q484.Scales Filter
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
open Q484.Upper Q484.MovingCompare
theorem rankStopSectionCoord {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field L] [Algebra K L] (τ : L →ₐ[K] ℂ)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (input : ∀ σ : K →+* ℂ, ∃ P, SignedPointPeriod (W.map σ) P)
    (hw1 : IsIntegral ℤ W.a₁) (hw2 : IsIntegral ℤ W.a₂)
    (hw3 : IsIntegral ℤ W.a₃) (hw4 : IsIntegral ℤ W.a₄)
    (hw6 : IsIntegral ℤ W.a₆) (r b₀ : ℕ)
    {A : AbelianVariety K} (Ext : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ Ext.total) (c : K) (k : Fin Ext.degree)
    (he : e ≫ projection (Fin 3) K = A.variety.hom) (a d : K)
    (image : Set.range e = ↑(vectorCubicSet a d))
    (g₂ : K) (data : MarkedArchClassical Ext e s c g₂)
    (deg : Ext.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ Ext.projection = standardMap A e i)
    {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ) {dim : ℕ} {α₁ : ℝ}
    (ha : 0 < α₁) (hα : α₁ ≤ exponent dim (2*r)) (hb : 2*r+59 ≤ b₀)
    (fields : ℕ → IntermediateField K L) [fin : ∀ i, FiniteDimensional K (fields i)]
    (β : ∀ i, killedBy (seq i^(2*r)) (A.pointsOver (fields i)) ≃+
      ZMod (seq i^(2*r)) × ZMod (seq i^(2*r)))
    (root : ∀ i, ZMod (seq i^(2*r)) ≃+ killedBy (seq i^(2*r)) (Additive (fields i)ˣ))
    (eF : ℕ) :
    letI : ∀ i, NumberField (fields i) := fun i => towerNumberField K (fields i)
    (∀ᶠ i in atTop, (Module.finrank ℚ (fields i) : ℝ) + Q484.Division.rootDiscr (fields i)
        ≤ (seq i : ℝ)^eF) →
    ∀ᶠ i in atTop, let m := seq i
    let N := m^(2*r)
    let F := ↥(fields i)
    let E := (W.baseChange F).toAffine
    ∀ [NeZero N] (D : WeierstrassCurve.Affine F) [D.IsElliptic]
      (h1 : D.a₁ = 0) (h2 : D.a₂ = 0) (h3 : D.a₃ = 0)
      (h4 : D.a₄ = -E.c₄/48) (h6 : D.a₆ = -E.c₆/864)
      (aff : A.pointsOver F ≃+ D.Point)
      (compat : ∀ z x y h, aff z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2, pivotRatios e 2 z hy = ![x,y,1]),
      let coord := chosenTowerCoord (N:=N) (F:=F) Ext e s c k
      (∀ t, ((root i t).val.toMul : F) ^ N = 1) ∧
      (∀ P, N • P = 0 → ∀ j, IsIntegral ℤ (((12*N^4:ℕ):F)*coord P j)) ∧
      (∀ (σ : F →+* ℂ) P, N • P = 0 → ∀ j, ‖σ (coord P j)‖ ≤ Real.exp ((smoothR m)^2)) ∧
      (jetOrder m:ℝ) ≤ precision α₁ m (Δ i)*(smoothR m)^(b₀+14) ∧
      0 ≤ (smoothR m)^2 ∧ (smoothR m)^2 ≤ (smoothR m)^(b₀+2) ∧
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ 1*(m:ℝ)^eF := by
  letI : ∀ i, NumberField (fields i) := fun i => towerNumberField K (fields i)
  intro size
  filter_upwards [scale.m_top.eventually (chosenTowerCoordActual W input hw1 hw2 hw3 hw4 hw6
    r b₀ Ext e s c k he a d image g₂ data deg hc hs), chosenTowerJet scale ha hα b₀ hb, size] with i h hj hf
  intro m N F E nz D _ h1 h2 h3 h4 h6 aff compat coord
  letI : (W.baseChange (fields i)).toAffine.IsElliptic := inferInstanceAs (W.map (algebraMap K (fields i))).IsElliptic
  obtain ⟨hr,hc₀,ha₀,hm₀,hm₁⟩ := h (τ.comp (fields i).val) D h1 h2 h3 h4 h6 aff compat (β i) (root i)
  exact ⟨hr,hc₀,ha₀,hj,hm₀,hm₁,by simpa only [one_mul] using hf⟩
#print axioms rankStopSectionCoord
end Q484.HeightFull
namespace Q484.HeightFull
open Q484.Height Q484.Crystal WeierstrassCurve
theorem rankStopSectionShort {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (M : WeierstrassCurve K) (g₂ g₃ : K) (e₂ : g₂ = M.c₄/12) (e₃ : g₃ = M.c₆/216) :
    let D := (markedShort g₂ g₃).baseChange F
    let E := M.baseChange F
    D.a₁ = 0 ∧ D.a₂ = 0 ∧ D.a₃ = 0 ∧ D.a₄ = -E.c₄/48 ∧ D.a₆ = -E.c₆/864 := by
  intro D E
  simp [D,E,markedShort,e₂,e₃,WeierstrassCurve.baseChange,WeierstrassCurve.map,
    c₄,c₆,b₂,b₄,b₆,map_div₀,map_ofNat] <;> constructor <;> ring
#print axioms rankStopSectionShort
end Q484.HeightFull
