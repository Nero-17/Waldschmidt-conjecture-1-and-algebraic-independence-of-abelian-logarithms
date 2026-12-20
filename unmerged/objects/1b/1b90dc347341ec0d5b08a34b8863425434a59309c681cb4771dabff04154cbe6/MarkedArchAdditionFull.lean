import Q484.HeightComplex.MarkedChartZeta
import Q484.HeightComplex.MarkedArchAddition
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Filter Topology
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1700000
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} [Algebra L ℂ] {c g₂ : L}

namespace MarkedArchClassical
variable (data : MarkedArchClassical E e s c g₂)


theorem chartAddition {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
    (D : EllipticChart J) (hS : D.S = data.S) (hX : D.X = FW.wp data.periods)
    (hXoff : ∀ z, data.S z ≠ 0 → data.X z = FW.wp data.periods z)
    (hY : D.Y = data.Y) (classicalDeriv : classicalZetaDerivative)
    (hdζ : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z)
    (hd : ∀ z u, data.S z ≠ 0 → data.S u ≠ 0 → data.S (z-u) ≠ 0 →
      data.X z - data.X u ≠ 0 → data.X (z-u) =
        ((data.Y z + data.Y u)/(2*(data.X z-data.X u)))^2 - data.X z - data.X u) (i : I) :
    FW.Addition data.periods D i (hpPoleMarks D i) := by
  have hq (j : J i) : data.S (D.q i j) ≠ 0 := hS ▸ D.hq i j
  have he (u : ℂ) (hu : data.S u ≠ 0) : D.X u = data.X u := by
    rw [hX,hXoff _ hu]
  have even (j : J i) : D.X (-D.q i j) = D.X (D.q i j) := by
    rw [he _ (data.chartNeg _ (hq j)),data.chartEvenX _ (hq j),he _ (hq j)]
  have good (z : ℂ) (hz : D.S z ≠ 0) (hn : ∀ j, D.X z - D.X (D.q i j) ≠ 0)
      (u : ℂ) (hu : u ∈ hpPoleMarks D i) (h0 : u ≠ 0) :
      data.S z ≠ 0 ∧ data.S u ≠ 0 ∧ data.X z - data.X u ≠ 0 := by
    rw [hS] at hz
    obtain ⟨j,rfl|rfl⟩ := hpPoleCover D i u hu h0
    · exact ⟨hz,hq j,by rw [← he _ hz,← he _ (hq j)]; exact hn j⟩
    · exact ⟨hz,data.chartNeg _ (hq j),by
        rw [data.chartEvenX _ (hq j),← he _ hz,← he _ (hq j)]; exact hn j⟩
  refine ⟨fun z => congrFun hX z,hpPoleCover D i,even,?_,?_⟩
  · intro z hz hn u hu h0
    obtain ⟨sz,su,hx⟩ := good z hz hn u hu h0
    rw [hY,← hXoff _ sz,he _ su]
    exact data.chartSimple (a := 0)
      (fun w hw => by rw [data.chartZetaEq classicalDeriv hdζ hXoff w hw,zero_mul,add_zero])
      z u sz su hx
  · intro z hz hn u hu h0
    obtain ⟨sz,su,hx⟩ := good z hz hn u hu h0
    have hs := data.chartSubNe z u sz su hx
    rw [hY,← hXoff _ sz,he _ su,← hXoff _ hs]
    exact hd z u sz su hs hx

#print axioms chartAddition
end MarkedArchClassical
end Q484.HeightFull
