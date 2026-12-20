import Q484.HeightFull.VectorOpenFraction
import Q484.HeightFull.VectorOpenPoint

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.Main Filter Topology
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (u : ℂ →+ A.pointsOver ℂ)
    (charts : ∀ x : ℂ, ∃ V : A.variety.left.Opens, IsAffineOpen V ∧
      (∀ᶠ z in 𝓝 x, (u z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V) ∧
      ∀ a : Γ(A.variety.left,V), ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧
        ∀ᶠ z in 𝓝 x, ∀ hz, ambientEval V (u z).toMul hz a = g z)
include charts
theorem markedAffineAt (x : ℂ) (U : A.variety.left.Opens)
    (hx : (u x).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U) :
    ∃ y : ℂ → (Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen A U),
      (∀ f, AnalyticAt ℂ (fun z => ev (y z) f) x) ∧
      ∀ᶠ z in 𝓝 x, y z ≫ vectorOpenMap A U = (u z).toMul := by
  classical
  obtain ⟨V,hv,mem,reg⟩ := charts x
  obtain ⟨h,le,hm⟩ := hv.exists_basicOpen_le (V := U)
    ⟨(u x).toMul.left (⊥ : PrimeSpectrum ℂ),hx⟩ mem.self_of_nhds
  obtain ⟨d,hd,ed⟩ := reg h
  have ne : d x ≠ 0 := by
    rw [← ed.self_of_nhds mem.self_of_nhds]
    exact (eval_nonzero _ h mem.self_of_nhds).mpr hm
  have hu : ∀ᶠ z in 𝓝 x, (u z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U := by
    filter_upwards [mem,ed,hd.continuousAt.eventually_ne ne] with z hz e hn
    exact le ((eval_nonzero _ h hz).mp ((e hz).trans_ne hn))
  let y := fun z => if h : (u z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U then
      vectorOpenPoint A U (u z) h else vectorOpenPoint A U (u x) hx
  have ey : ∀ᶠ z in 𝓝 x, y z ≫ vectorOpenMap A U = (u z).toMul := by
    filter_upwards [hu] with z hz
    simp only [y,dif_pos hz,vectorOpenPoint_fac]
  refine ⟨y,vectorOpenFractionAnalytic A U V hv y x ?_ ?_,ey⟩
  · filter_upwards [mem,ey] with z hz he
    rwa [he]
  · intro a
    obtain ⟨g,hg,eg⟩ := reg a
    refine ⟨g,hg,?_⟩
    filter_upwards [eg,ey] with z hz he
    rwa [he]

theorem markedAffineCharts {T : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T]
    (U : ℂ → A.variety.left.Opens) (s : ∀ x, vectorOpen A (U x) ⟶ T)
    (mem : ∀ x, (u x).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U x) :
    ∃ r : ℂ → ℂ → schemePoints T (Over.mk (fieldSpecMap K ℂ)),
      ∀ x, ∃ y : ℂ → (Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen A (U x)),
        (∀ f, AnalyticAt ℂ (fun z => ev (y z) f) x) ∧
        ∀ᶠ z in 𝓝 x, y z ≫ vectorOpenMap A (U x) = (u z).toMul ∧
          r x z = Additive.ofMul (y z ≫ s x) := by
  choose y hy he using fun x => markedAffineAt u charts x (U x) (mem x)
  exact ⟨fun x z => Additive.ofMul (y x z ≫ s x),fun x =>
    ⟨y x,hy x,(he x).mono fun _ h => ⟨h,rfl⟩⟩⟩

#print axioms markedAffineCharts
end Q484.HeightFull
