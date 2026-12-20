import Q484.HeightFull.VectorArchInput
import Q484.HeightFull.VectorArchPeriods
import Q484.HeightFull.VectorArchSurj
import Q484.HeightFull.VectorArchProjection
import Q484.HeightFull.VectorArchSigma
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (W : WeierstrassCurve.Affine K)
local notation "C₀" => ((W.baseChange K).baseChange ℂ).toProjective

theorem markedArchNormalized [Algebra K ℂ] [(C₀).IsElliptic]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet W.a₄ W.a₆))
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (E : VectorExtension A) (deg : E.degree = 1)
    (t : ∀ k, standardObject A e k ⟶ E.total) (c : Fin E.degree → K)
    (k : Fin E.degree) (hc : c ≠ 0) (readout : VectorArchReadout e E t c k)
    (r : VectorArchInput e W)
    (normalized : ∀ z, r.S z ≠ 0 → HasDerivAt (fun w => deriv r.S w / r.S w)
      (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z) :
    ∃ data : MarkedArchClassical E e t (c k) (-4*W.a₄),
      data.periods = vectorArchPeriods r.a r.b r.hi ∧
      data.X = (⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP ∧
      data.ζ = (fun w => deriv r.S w / r.S w) ∧ data.S = r.S ∧
      (∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z) ∧
      ∀ z w, E.project _ (data.expV (z,w)) = data.projC z := by
  let L : PeriodPair := ⟨r.a,r.b,r.hi⟩
  obtain ⟨l,surj,lat,hx,hz,mem,coords⟩ := vectorArchProjection (A:=A) (F:=K) e W he image
    h₁ h₂ h₃ r.coord r.exp r.surj L r.kernel r.aff
  obtain ⟨h,span⟩ := vectorSigmaBasis r.a r.b r.u r.v r.hi r.diff r.one r.zeros r.first r.second
  have odd := vectorSigmaOdd h L r.norm r.zeros (fun z => (span z).mp)
  have eqn (z : ℂ) (hn : z ∉ L.lattice) : (L.derivWeierstrassP z/2)^2 =
      L.weierstrassP z^3 + algebraMap K ℂ W.a₄ * L.weierstrassP z + algebraMap K ℂ W.a₆ := by
    obtain ⟨p,_⟩ := r.aff z hn
    have val := (WeierstrassCurve.Affine.equation_iff _ _).mp p.1
    simp only [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₁,h₂,h₃,map_zero,
      zero_mul,add_zero] at val
    exact val
  obtain ⟨D,d,hD,ode⟩ := vectorArchSigma h L odd r.zeros (fun z => (span z).mp) W.a₄ W.a₆ eqn
  have zeros (z : ℂ) := (r.zeros z).trans (lat z).symm
  have ex (z : ℂ) := (lat z).trans (span z)
  have inj := vectorLatticeMap_injective r.a r.b r.hi
  obtain ⟨b₀,_,common⟩ := readout
  obtain ⟨expV,vert,per,_,proj,ch,_⟩ := common h d L l zeros lat ex inj surj hx hz mem coords
  have onto := vectorArchSurj E deg c hc l ex inj surj (vectorLocalAtZero E e t)
    (fun z => deriv r.S z / r.S z) expV proj ch
  have ce : (fun _ : Fin E.degree => c k) = c := by
    funext j
    exact congrArg c (Fin.ext (by omega))
  refine ⟨⟨l,_,_,vectorArchPeriods r.a r.b r.hi,vectorArchPeriods_eq r.a r.b r.hi,
    surj,ex,r.S,D,L.weierstrassP,L.derivWeierstrassP,(fun w => deriv r.S w / r.S w),d,h,hD,zeros,ode,?_,expV,onto,?_,vert,per,?_⟩,rfl,rfl,rfl,rfl,normalized,proj⟩
  · intro z hn
    have nz := mt (lat z).mpr hn
    exact ⟨mem z nz,coords z nz⟩
  · rw [ce]
    exact ch
  · intro a b hab
    rw [← proj a b,hab,map_zero]
#print axioms markedArchNormalized
end Q484.HeightFull



