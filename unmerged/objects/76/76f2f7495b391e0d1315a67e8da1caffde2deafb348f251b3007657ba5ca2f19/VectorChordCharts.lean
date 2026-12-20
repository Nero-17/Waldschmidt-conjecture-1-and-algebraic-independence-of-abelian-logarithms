import Q484.HeightFull.VectorChordGerm
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddSection
open Q484.Projection.ProjectiveChart Filter Topology
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {K I : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (u : ℂ →+ A.pointsOver ℂ)

def VectorChartAt (a : I) (b : ℂ → E.ambientPoints ℂ) (z : ℂ) : Prop :=
  ∃ g : ℂ → I → ℂ, (∀ j, AnalyticAt ℂ (fun t => g t j) z) ∧
    ∀ᶠ t in 𝓝 z, ∃ h : (u t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K a,
      b t = sectionValueAt E e s a (u t) h ∧ g t = pivotRatios e a (u t) h

include he hs in
theorem vectorChordCharts (T : E.ambientPoints ℂ → ℂ) (d : Fin E.degree) (c : ℂ)
    (read : ∀ x, T (E.ambientKernel ℂ x) = c * x d)
    {a b k : I} {f g h : ℂ → E.ambientPoints ℂ} {z w : ℂ}
    (l : VectorChartAt E e s u a f z) (m : VectorChartAt E e s u b g w)
    (r : VectorChartAt E e s u k h (z+w)) :
    AnalyticAt ℂ (fun t => T (f t + g w - h (t+w))) z := by
  obtain ⟨x,hx,ex⟩ := l
  obtain ⟨y,_,ey⟩ := m
  obtain ⟨v,hv,ev⟩ := r
  have ha : AnalyticAt ℂ (fun t : ℂ => t+w) z := analyticAt_id.add analyticAt_const
  refine vectorChordGerm E e he s hs ![a,b,k] T d c read ![f,fun _ => g w,fun t => h (t+w)] z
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
#print axioms vectorChordCharts
end Q484.HeightFull
