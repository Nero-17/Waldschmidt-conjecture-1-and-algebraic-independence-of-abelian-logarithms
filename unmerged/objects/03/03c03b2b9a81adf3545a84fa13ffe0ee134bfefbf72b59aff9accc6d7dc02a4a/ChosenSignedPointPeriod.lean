import Q484.HeightFull.ChosenSignedPointArch
import Q484.HeightFull.VectorArchInput
import Q484.HeightFull.VectorArchShort

namespace Q484.Height
open Q484.Crystal Q484.CrystalFull Q484.HeightFull Q484.Geometry
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open scoped Classical PeriodPair CategoryTheory.MonObj
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

def SignedPointPeriod (W : WeierstrassCurve ℂ) (L : PeriodPair) : Prop :=
  ∃ π : ℂ →+ W.toAffine.Point, (∀ z, π z = 0 ↔ z ∈ L.lattice) ∧
    (∀ z ∉ L.lattice,
      ℘[L] z = affineCoords W.toAffine (π z) false + W.b₂/12 ∧
      ℘'[L] z = 2*affineCoords W.toAffine (π z) true +
        W.a₁*affineCoords W.toAffine (π z) false + W.a₃) ∧ Function.Surjective π

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (e₀ : A.variety.left ⟶ space (Fin 3) K) (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]

theorem signed_period_input (σ : K →+* ℂ)
    (r : letI := σ.toAlgebra
         letI := vectorArchShortElliptic g₂ g₃ σ
         VectorArchInput (A:=A) e₀ (markedShort g₂ g₃)) :
    ∃ L, SignedPointPeriod ((markedShort g₂ g₃).map σ) L := by
  letI := σ.toAlgebra
  letI := vectorArchShortElliptic g₂ g₃ σ
  let W := ((markedShort g₂ g₃).baseChange K).baseChange ℂ
  have he : (markedShort g₂ g₃).map σ = W := by
    simp only [W,WeierstrassCurve.baseChange,WeierstrassCurve.map,show algebraMap K K = RingHom.id K from rfl,
      RingHom.id_apply,RingHom.algebraMap_toAlgebra]
  rw [he]
  refine ⟨⟨r.a,r.b,r.hi⟩,r.exp,r.kernel,?_,r.surj⟩
  intro z hz
  obtain ⟨h,eq⟩ := r.aff z hz
  obtain ⟨h₁,h₂,h₃,_⟩ := vectorArchShortAt g₂ g₃ σ
  rw [eq]
  let L : PeriodPair := ⟨r.a,r.b,r.hi⟩
  change ℘[L] z = ℘[L] z + W.b₂/12 ∧ ℘'[L] z = 2*(℘'[L] z/2) + W.a₁*℘[L] z + W.a₃
  simp only [W,WeierstrassCurve.b₂,h₁,h₂,h₃]
  constructor <;> ring

theorem signed_period_family
    (input : ∀ σ : K →+* ℂ, letI := σ.toAlgebra
                            letI := vectorArchShortElliptic g₂ g₃ σ
                            VectorArchInput (A:=A) e₀ (markedShort g₂ g₃)) :
    ∃ S : Finset PeriodPair, ∀ (F : Type) [Field F] [Algebra K F] (j : F →+* ℂ),
      ∃ L ∈ S, SignedPointPeriod (((markedShort g₂ g₃).baseChange F).map j) L := by
  choose L hl using fun σ => signed_period_input e₀ g₂ g₃ σ (input σ)
  letI := Fintype.ofFinite (K →+* ℂ)
  refine ⟨Finset.univ.image L,?_⟩
  intro F _ _ j
  let σ := j.comp (algebraMap K F)
  refine ⟨L σ,Finset.mem_image_of_mem _ (Finset.mem_univ σ),?_⟩
  have he : ((markedShort g₂ g₃).baseChange F).map j = (markedShort g₂ g₃).map σ := rfl
  rw [he]
  exact hl σ
#print axioms signed_period_family
end Q484.Height
