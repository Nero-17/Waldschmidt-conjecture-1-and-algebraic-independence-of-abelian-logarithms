import Q484.HeightFull.MarkedChordCharts
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddSection
open Q484.Projection.ProjectiveChart Filter Topology Q484.Height.IntegralTorus
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {K I : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {T : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T]
    (π : T ⟶ A.variety) [IsMonHom π] (inc : schemeTorus K Unit ⟶ T)
    {t : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K)))} (sq : IsPullback inc t π 1)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ T)
    (hs : ∀ i, s i ≫ π = standardMap A e i)
    (u : ℂ →+ A.pointsOver ℂ)
local notation "Pt" => schemePoints T (Over.mk (fieldSpecMap K ℂ))

include sq he hs in
theorem markedUnitChartSmooth (readC : Pt → ℂ)
    (read : ∀ c : ℂˣ, readC (Additive.ofMul (unitPoint K ℂ Unit (fun _ => Additive.ofMul c) ≫ inc)) = (c : ℂ))
    (r : ℂ → ℂ → Pt) (charts : ∀ x, ∃ a, MarkedChartAt e s u a (r x) x)
    (v : ℂ) (b : Pt) (atv : r v v = b) :
    ∀ x, AnalyticAt ℂ (fun z => readC (r x z + b - r (x+v) (z+v))) x := by
  intro x
  obtain ⟨_,hx⟩ := charts x
  obtain ⟨_,hv⟩ := charts v
  obtain ⟨_,hsum⟩ := charts (x+v)
  rw [← atv]
  exact markedChordCharts π inc sq e he s hs u readC read hx hv hsum

include sq he hs in
theorem markedUnitChartComparisonSmooth {H B : Type} [AddCommGroup H] [AddCommGroup B]
    (φ : H →+ B) (bad : Set H) (log : B → ℂ)
    (baseMap : B →+ A.pointsOver ℂ) (sec : A.pointsOver ℂ → Pt)
    (i : Additive ℂˣ →+ Pt)
    (hi : ∀ c : ℂˣ, i (Additive.ofMul c) =
      Additive.ofMul (unitPoint K ℂ Unit (fun _ => Additive.ofMul c) ≫ inc))
    (readC : Pt → ℂ) (read : ∀ c : ℂˣ, readC (i (Additive.ofMul c)) = c)
    (r : ℂ → ℂ → Pt) (charts : ∀ x, ∃ a, MarkedChartAt e s u a (r x) x)
    (atv : ∀ a, a ∉ bad → r (log (φ a)) (log (φ a)) = sec (baseMap (φ a))) :
    ∀ a, a ∉ bad → ∀ x, AnalyticAt ℂ (fun z =>
      readC (r x z + sec (baseMap (φ a)) - r (x+log (φ a)) (z+log (φ a)))) x := by
  intro a ha
  exact markedUnitChartSmooth π inc sq e he s hs u readC (fun c => by rw [← hi,read])
    r charts _ _ (atv a ha)

#print axioms markedUnitChartSmooth
#print axioms markedUnitChartComparisonSmooth
end Q484.HeightFull
