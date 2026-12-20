import Q484.AddChange.Pivot
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.AddChange Q484.Main
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) (y : A.pointsOver ℂ)

theorem vectorProjectiveInfinity (X Y : ℂ)
    (hz : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : pivotRatios e 2 y hz = ![X,Y/2,1]) (hn : Y ≠ 0) :
    ∃ h : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
      pivotRatios e 1 y h = ![2*X/Y,1,2/Y] := by
  have hc (j : Fin 3) : affineCoord (y.toMul.left ≫ e) 2 hz j = ![X,Y/2,1] j :=
    (chartEval e 2 y.toMul hz j).symm.trans (congrFun coords j)
  have h : inChart (y.toMul.left ≫ e) 1 :=
    (affineCoord_ne (y.toMul.left ≫ e) 2 hz 1).mp (by rw [hc]; exact div_ne_zero hn (by norm_num))
  refine ⟨h,?_⟩
  funext j
  unfold pivotRatios
  rw [chartEval e 1 y.toMul h]
  apply mul_left_cancel₀ (show Y / 2 ≠ 0 from div_ne_zero hn (by norm_num))
  have hm := affineCoord_mul (y.toMul.left ≫ e) 2 1 hz h j
  rw [hc,hc] at hm
  refine hm.symm.trans ?_
  fin_cases j <;> simp <;> field_simp <;> ring

theorem vectorProjectiveOrigin
    (hx : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 0)
    (hz : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 2) :
    ∃ h : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
      pivotRatios e 1 y h = ![0,1,0] := by
  obtain ⟨x,n⟩ := normalized_exists (y.toMul.left ≫ e)
  obtain ⟨j,hj⟩ := n.unit
  have h : inChart (y.toMul.left ≫ e) 1 := by
    have hm := (n.mem j).mp (hj ▸ (by exact one_ne_zero) : x j ≠ 0)
    fin_cases j
    · exact (hx hm).elim
    · exact hm
    · exact (hz hm).elim
  refine ⟨h,?_⟩
  funext k
  unfold pivotRatios
  rw [chartEval e 1 y.toMul h]
  fin_cases k
  · exact not_ne_iff.mp (fun hn => hx ((affineCoord_ne _ 1 h 0).mp hn))
  · exact affineCoord_self _ _ h
  · exact not_ne_iff.mp (fun hn => hz ((affineCoord_ne _ 1 h 2).mp hn))

#print axioms vectorProjectiveInfinity
#print axioms vectorProjectiveOrigin
end Q484.HeightFull
