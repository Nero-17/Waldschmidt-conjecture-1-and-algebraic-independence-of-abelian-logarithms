import Q484.HeightFull.VectorChordRegular

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddSection
open Q484.Projection.ProjectiveChart Filter Topology
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {K I : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)

include he hs in
theorem vectorChordGerm (a : Fin 3 → I) (T : E.ambientPoints ℂ → ℂ)
    (d : Fin E.degree) (c : ℂ)
    (read : ∀ x, T (E.ambientKernel ℂ x) = c * x d)
    (b : Fin 3 → ℂ → E.ambientPoints ℂ) (z : ℂ)
    (coord : Fin 3 → ℂ → I → ℂ)
    (ha : ∀ r j, AnalyticAt ℂ (fun w => coord r w j) z)
    (localData : ∀ᶠ w in 𝓝 z, ∃ y : Fin 3 → A.pointsOver ℂ,
      ∃ hy : ∀ r, (y r).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K (a r),
        y 0 + y 1 = y 2 ∧ (∀ r, b r w = sectionValueAt E e s (a r) (y r) (hy r)) ∧
          ∀ r, coord r w = pivotRatios e (a r) (y r) (hy r)) :
    AnalyticAt ℂ (fun w => T (b 0 w + b 1 w - b 2 w)) z := by
  obtain ⟨P,hP⟩ := vectorChordRegular E e he s hs a
  let g := fun w (j : Fin 3 × I) => coord j.1 w j.2
  have h := vectorChordAnalytic (P d) g z (fun j => ha j.1 j.2)
  apply ((show AnalyticAt ℂ (fun _ => c) z from analyticAt_const).mul h).congr
  filter_upwards [localData] with w hw
  obtain ⟨y,hy,add,bv,co⟩ := hw
  have hgw : g w = fun j : Fin 3 × I => pivotRatios e (a j.1) (y j.1) (hy j.1) j.2 := by
    funext j
    exact congrFun (co j.1) j.2
  have eq := hP ℂ y hy add
  dsimp only at eq
  simp only [Pi.mul_apply,bv,eq,read,hgw]
#print axioms vectorChordGerm
end Q484.HeightFull
