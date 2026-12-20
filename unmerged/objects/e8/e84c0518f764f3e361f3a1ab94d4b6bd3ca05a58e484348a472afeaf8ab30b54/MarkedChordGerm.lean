import Q484.HeightFull.VectorChordRegular
import Q484.HeightFull.MarkedChordRegular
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
theorem markedChordGerm (a : Fin 3 → I)
    (R : Pt → ℂ)
    (read : ∀ c : ℂˣ, R (Additive.ofMul (unitPoint K ℂ Unit (fun _ => Additive.ofMul c) ≫ inc)) = (c : ℂ))
    (b : Fin 3 → ℂ → Pt) (z : ℂ)
    (coord : Fin 3 → ℂ → I → ℂ)
    (ha : ∀ r j, AnalyticAt ℂ (fun w => coord r w j) z)
    (localData : ∀ᶠ w in 𝓝 z, ∃ y : Fin 3 → A.pointsOver ℂ,
      ∃ hy : ∀ r, (y r).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K (a r),
        y 0 + y 1 = y 2 ∧ (∀ r, b r w = markedSectionValueAt e s (a r) (y r) (hy r)) ∧
          ∀ r, coord r w = pivotRatios e (a r) (y r) (hy r)) :
    AnalyticAt ℂ (fun w => R (b 0 w + b 1 w - b 2 w)) z := by
  obtain ⟨P,hP⟩ := markedChordRegular π inc sq e he s hs a
  let g := fun w (j : Fin 3 × I) => coord j.1 w j.2
  apply (vectorChordAnalytic P g z (fun j => ha j.1 j.2)).congr
  filter_upwards [localData] with w hw
  obtain ⟨y,hy,add,bv,co⟩ := hw
  have hgw : g w = fun j : Fin 3 × I => pivotRatios e (a j.1) (y j.1) (hy j.1) j.2 := by
    funext j
    exact congrFun (co j.1) j.2
  obtain ⟨c,eq,eval⟩ := hP ℂ y hy add
  dsimp only at eq
  simp only [bv,eq,read,hgw,eval]
#print axioms markedChordGerm
end Q484.HeightFull
