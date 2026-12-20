import Q484.SignedFull.DirectPsiManyCoordPeriod
import Q484.HeightFull.RankStopSectionCoord
import Q484.HeightFull.MarkedOrbitIdentify
import Q484.HeightComplex.RankShortField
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
set_option quotPrecheck false
open Q484.Curve
variable {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field L] [Algebra K L] (τ : L →ₐ[K] ℂ)
    (D : WeierstrassCurve.Affine ℤ) (hD : D.Δ ≠ 0)
local notation "g₂" => (algebraMap ℚ K ((D.c₄ : ℚ)/12))
local notation "g₃" => (algebraMap ℚ K ((D.c₆ : ℚ)/216))
local notation "W₁" => (markedShort g₂ g₃)
local notation "C₀" => (((W₁).baseChange K).baseChange ℂ).toAffine
local notation "M₀" => (D.map (Int.castRingHom K))
include τ hD in
theorem rankStopSectionCoordGeo
    (input : ∀ σ : K →+* ℂ, ∃ P, SignedPointPeriod ((M₀).map σ) P)
    (r b₀ : ℕ)
    {A : AbelianVariety K} (Ext : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ Ext.total) (c : K) (k : Fin Ext.degree)
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet (W₁).a₄ (W₁).a₆))
    [(C₀).IsElliptic] (u : A.pointsOver ℂ ≃+ (C₀).Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple C₀, tripleToAffine C₀ P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (data : MarkedArchClassical Ext e s c g₂)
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
    ∀ [NeZero N],

      let coord := chosenTowerCoord (N:=N) (F:=F) Ext e s c k
      (∀ t, ((root i t).val.toMul : F) ^ N = 1) ∧
      (∀ P, N • P = 0 → ∀ j, IsIntegral ℤ (((12*N^4:ℕ):F)*coord P j)) ∧
      (∀ (σ : F →+* ℂ) P, N • P = 0 → ∀ j, ‖σ (coord P j)‖ ≤ Real.exp ((smoothR m)^2)) ∧
      (jetOrder m:ℝ) ≤ precision α₁ m (Δ i)*(smoothR m)^(b₀+14) ∧
      0 ≤ (smoothR m)^2 ∧ (smoothR m)^2 ≤ (smoothR m)^(b₀+2) ∧
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ 1*(m:ℝ)^eF := by


  letI : ∀ i, NumberField (fields i) := fun i => towerNumberField K (fields i)
  intro size
  letI := rankShortField D hD K

  letI : (M₀).IsElliptic := by
    constructor
    simp only [WeierstrassCurve.Affine.map, WeierstrassCurve.map_Δ, Int.coe_castRingHom, isUnit_iff_ne_zero]
    exact_mod_cast hD
  have eq₂ : g₂ = (M₀).c₄ / 12 := by rw [WeierstrassCurve.map_c₄]; simp
  have eq₃ : g₃ = (M₀).c₆ / 216 := by rw [WeierstrassCurve.map_c₆]; simp
  have h := chosenTowerCoordActual M₀ input
    (isIntegral_intCast _) (isIntegral_intCast _) (isIntegral_intCast _)
    (isIntegral_intCast _) (isIntegral_intCast _) r b₀ Ext e s c k he _ _ image g₂ data deg hc hs

  filter_upwards [scale.m_top.eventually h,chosenTowerJet scale ha hα b₀ hb,size] with i hi hj hf
  intro m N F nz
  let σ := τ.comp (fields i).val
  letI : Algebra (fields i) ℂ := σ.toRingHom.toAlgebra
  letI : IsScalarTower K (fields i) ℂ := IsScalarTower.of_algebraMap_eq fun a => (σ.commutes a).symm
  obtain ⟨aff,compat⟩ := markedOrbitIdentify (F:=fields i) e g₂ g₃ he image u rep
  obtain ⟨h1,h2,h3,h4,h6⟩ := rankStopSectionShort (F:=fields i) M₀ g₂ g₃ eq₂ eq₃
  letI : ((W₁).baseChange (fields i)).IsElliptic :=
    inferInstanceAs ((W₁).map (algebraMap K (fields i))).IsElliptic
  letI : (WeierstrassCurve.baseChange M₀ (fields i)).toAffine.IsElliptic := inferInstanceAs (WeierstrassCurve.map M₀ (algebraMap K (fields i))).IsElliptic
  letI : DecidableEq (fields i) := Classical.typeDecidableEq _
  obtain ⟨hr,hh,ha₀,hm₀,hm₁⟩ := hi σ ((W₁).baseChange (fields i)) h1 h2 h3 h4 h6 aff compat (β i) (root i)
  exact ⟨hr,hh,ha₀,hj,hm₀,hm₁,by simpa only [one_mul] using hf⟩
#print axioms rankStopSectionCoordGeo
open Q484.Signed.Direct
open scoped PeriodPair
include hD in
theorem rankStopSectionCoordPeriod {A : AbelianVariety K} (e : A.variety.left ⟶ space (Fin 3) K)
    (family : letI := rankShortField D hD K
              ∀ σ : K →+* ℂ, letI := σ.toAlgebra;
                              letI := vectorArchShortElliptic g₂ g₃ σ;
                              ∃ r : VectorArchInput (A:=A) e (markedShort g₂ g₃), ∀ z, r.S z ≠ 0 →
                                 HasDerivAt (fun w => deriv r.S w / r.S w) (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z) :
    ∀ σ : K →+* ℂ, ∃ P, SignedPointPeriod ((M₀).map σ) P := by
  letI := rankShortField D hD K
  letI : (M₀).IsElliptic := by
    constructor
    simp only [WeierstrassCurve.Affine.map, WeierstrassCurve.map_Δ, Int.coe_castRingHom, isUnit_iff_ne_zero]
    exact_mod_cast hD
  have eq₂ : g₂ = (M₀).c₄ / 12 := by rw [WeierstrassCurve.map_c₄]; simp
  have eq₃ : g₃ = (M₀).c₆ / 216 := by rw [WeierstrassCurve.map_c₆]; simp
  intro σ
  obtain ⟨r,_⟩ := family σ
  obtain ⟨P,h⟩ := signed_period_input e g₂ g₃ σ r
  refine ⟨P,psiManyCoord_period ((M₀).map σ) P ?_⟩
  have hh : WeierstrassCurve.map W₁ σ = markedShort (σ g₂) (σ g₃) := markedShort_map σ g₂ g₃
  change SignedPointPeriod (WeierstrassCurve.map W₁ σ) P at h
  rw [hh,eq₂,eq₃,map_div₀,map_div₀,map_ofNat,map_ofNat] at h
  change SignedPointPeriod (markedShort ((WeierstrassCurve.map M₀ σ).c₄/12) ((WeierstrassCurve.map M₀ σ).c₆/216)) P
  rw [WeierstrassCurve.map_c₄,WeierstrassCurve.map_c₆]
  exact h
#print axioms rankStopSectionCoordPeriod
end Q484.HeightFull
