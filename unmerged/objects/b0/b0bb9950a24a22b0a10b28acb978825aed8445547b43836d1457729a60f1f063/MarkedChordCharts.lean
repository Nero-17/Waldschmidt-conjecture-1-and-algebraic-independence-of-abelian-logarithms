import Q484.HeightFull.MarkedChordGerm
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

def MarkedChartAt (a : I) (b : ℂ → Pt) (z : ℂ) : Prop :=
  ∃ g : ℂ → I → ℂ, (∀ j, AnalyticAt ℂ (fun t => g t j) z) ∧
    ∀ᶠ t in 𝓝 z, ∃ h : (u t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K a,
      b t = markedSectionValueAt e s a (u t) h ∧ g t = pivotRatios e a (u t) h

include sq he hs in
theorem markedChordCharts
    (R : Pt → ℂ)
    (read : ∀ c : ℂˣ, R (Additive.ofMul (unitPoint K ℂ Unit (fun _ => Additive.ofMul c) ≫ inc)) = (c : ℂ))
    {a b k : I} {f g h : ℂ → Pt} {z w : ℂ}
    (l : MarkedChartAt e s u a f z) (m : MarkedChartAt e s u b g w)
    (r : MarkedChartAt e s u k h (z+w)) :
    AnalyticAt ℂ (fun t => R (f t + g w - h (t+w))) z := by
  obtain ⟨x,hx,ex⟩ := l
  obtain ⟨y,_,ey⟩ := m
  obtain ⟨v,hv,ev⟩ := r
  have ha : AnalyticAt ℂ (fun t : ℂ => t+w) z := analyticAt_id.add analyticAt_const
  refine markedChordGerm π inc sq e he s hs ![a,b,k] R read ![f,fun _ => g w,fun t => h (t+w)] z
    ![x,fun _ => y w,fun t => v (t+w)] ?_ ?_
  · intro i j
    fin_cases i
    · exact hx j
    · exact analyticAt_const
    · exact (hv j).comp (f := fun t : ℂ => t+w) ha
  · obtain ⟨h₂,g₂,y₂⟩ := ey.self_of_nhds
    filter_upwards [ex,ha.continuousAt.eventually ev] with t ht ht'
    obtain ⟨h₁,g₁,y₁⟩ := ht
    obtain ⟨h₃,g₃,y₃⟩ := ht'
    refine ⟨![u t,u w,u (t+w)],?_,(map_add u t w).symm,?_,?_⟩
    · intro j
      fin_cases j
      · exact h₁
      · exact h₂
      · exact h₃
    · intro j
      fin_cases j
      · exact g₁
      · exact g₂
      · exact g₃
    · intro j
      fin_cases j
      · exact y₁
      · exact y₂
      · exact y₃
#print axioms markedChordCharts
end Q484.HeightFull

