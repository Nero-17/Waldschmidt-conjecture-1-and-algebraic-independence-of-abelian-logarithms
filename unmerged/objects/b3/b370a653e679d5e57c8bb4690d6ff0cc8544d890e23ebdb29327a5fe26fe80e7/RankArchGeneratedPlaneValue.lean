import Q484.HeightFull.RankArchTorusVectorOrbit
import Q484.HeightFull.RankArchTorusSectionRead
import Q484.Height.BernardiActualPoint
import Q484.HeightComplex.RankMultipleFree

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height Q484.HeightDisk PowerSeries
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {K F L : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total) (c : K) (k : Fin E.degree)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (B : WeierstrassCurve.Affine ℤ)
local notation "D" => WeierstrassCurve.map B (Int.castRingHom ℚ_[p])
local notation "M" => WeierstrassCurve.map B (Int.castRingHom ℚ)

theorem rankArchGeneratedPlaneValue [NumberField K] [Algebra K ℂ]
    [(D).IsElliptic] (W T : PowerSeries ℚ_[p])
    (hw : LongWEquation D W)
    (hflow : derivative (PowerSeries.X*T) = PowerSeries.subst (PowerSeries.X*T) (longField D W))
    (σ : F →+* L) (U Z : PowerSeries L)
    (hu : LongWEquation ((B.map (Int.castRingHom F)).map σ) U)
    (hZ : derivative (PowerSeries.X*Z) = PowerSeries.subst (PowerSeries.X*Z)
      (longField ((B.map (Int.castRingHom F)).map σ) U))
    (q : (M).toAffine.Point →+ ℚ_[p]) (log : (D).toAffine.Point →+ ℚ_[p])
    (same : log.comp (bernardiActualPoint B p) = q)
    {I G : Type} [Fintype I] [LinearOrder I] [AddCommGroup G]
    (R : I → (M).toAffine.Point) (free : LinearIndependent ℤ R)
    (n : ℕ) (hn : 0 < n)
    (law : ∀ X₀ : (D).toAffine.Point,
      ‖log (n • X₀)‖ ≤ ((p:ℝ)^10)⁻¹ ∧ n • X₀ = longGroupPoint D W T (log (n • X₀)))
    (h : I → G →+ E.ambientPoints F) (r : G) :
    let P := fun i => n • R i
    let t := fun a => longL D W T (q a) - 1 / (-2 * longShortX D W T (q a) / longShortY D W T (q a))
    let f := algebraMap ℚ_[p] L
    ∀ (hs : ∀ i, (markedOrbitS M (P i) : ℚ_[p]) =
      -2 * longShortX D W T (q (P i)) / longShortY D W T (q (P i)))
    (hb : ∀ i, rankArchTorusSectionBeta E e s c k (h i r) = -(1 / (markedOrbitS M (P i) : F)))
    (j : PairIndex I),
    let z := f (q (P j.val.1))
    let v := f (t (P j.val.1))
    let u := f (q (P j.val.2))
    ‖z‖ ≤ ((p:ℝ)^6)⁻¹ ∧ ‖v‖ ≤ ((p:ℝ)^6)⁻¹ ∧ ‖u‖ ≤ ((p:ℝ)^6)⁻¹ ∧
    z ≠ 0 ∧ u ≠ 0 ∧
    σ (rankArchTorusSectionBeta E e s c k (h j.val.1 r)) =
      v - longL ((B.map (Int.castRingHom F)).map σ) U Z z := by
  intro P t f hs hb j z v u
  have spec (i : I) : ‖q (P i)‖ ≤ ((p:ℝ)^10)⁻¹ ∧ q (P i) ≠ 0 := by
    have eq : q (P i) = log (n • bernardiActualPoint B p (R i)) := by
      rw [← same,AddMonoidHom.comp_apply,show P i = n • R i from rfl,map_nsmul]
    rw [eq]
    obtain ⟨hd,he⟩ := law (bernardiActualPoint B p (R i))
    refine ⟨hd,fun hz => ?_⟩
    rw [hz,longGroupPoint_zero] at he
    exact (rankMultipleFree free n hn).ne_zero i
      ((map_eq_zero_iff _ (bernardiActualPoint_injective B p)).mp (by rw [map_nsmul,he]))
  have h1 := IsUltrametricDist.norm_intCast_le_one ℚ_[p] B.a₁
  have h2 := IsUltrametricDist.norm_intCast_le_one ℚ_[p] B.a₂
  have h3 := IsUltrametricDist.norm_intCast_le_one ℚ_[p] B.a₃
  have h4 := IsUltrametricDist.norm_intCast_le_one ℚ_[p] B.a₄
  have h6 := IsUltrametricDist.norm_intCast_le_one ℚ_[p] B.a₆
  have hc₄ : f ((D).c₄/12) = ((B.map (Int.castRingHom F)).map σ).c₄/12 := by
    simp only [WeierstrassCurve.map_c₄,map_div₀,map_ofNat,Int.coe_castRingHom,map_intCast]
  have hc₆ : f ((D).c₆/216) = ((B.map (Int.castRingHom F)).map σ).c₆/216 := by
    simp only [WeierstrassCurve.map_c₆,map_div₀,map_ofNat,Int.coe_castRingHom,map_intCast]
  obtain ⟨_,hz,ht,hv⟩ := rankArchTorusVectorOrbit p σ D W T h1 h2 h3 h4 h6 hw hflow _
    U Z hu hZ hc₄ hc₆ M P q (fun i => (spec i).2) (fun i => (spec i).1) hs j _ (hb j.val.1)
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hq : ‖q (P j.val.2)‖ ≤ ((p:ℝ)^6)⁻¹ :=
    (spec _).1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 (by decide)))
  exact ⟨by simpa only [z,f,norm_algebraMap'] using hz,
    by simpa only [v,t,f,norm_algebraMap'] using ht,
    by simpa only [u,f,norm_algebraMap'] using hq,
    (map_ne_zero_iff f f.injective).mpr (spec _).2,
    (map_ne_zero_iff f f.injective).mpr (spec _).2,hv⟩
#print axioms rankArchGeneratedPlaneValue
end Q484.HeightFull


