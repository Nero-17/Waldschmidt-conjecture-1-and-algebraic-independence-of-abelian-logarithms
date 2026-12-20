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

theorem signed_point_short_arch
    (input : ∀ σ : K →+* ℂ, letI := σ.toAlgebra
                            letI := vectorArchShortElliptic g₂ g₃ σ
                            VectorArchInput (A:=A) e₀ (markedShort g₂ g₃)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      [DecidableEq F] (k : Type) [Field k] [DecidableEq k] (D : WeierstrassCurve k)
      (N : ℕ) (_ : 0 < N) (_ : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2),
      let E := (markedShort g₂ g₃).baseChange F
      ∀ e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point,
      ∃ b : D.toAffine.Point → F, JetModelSlopeLaw D E e b ∧
      ∀ b : D.toAffine.Point → F, JetModelSlopeLaw D E e b →
      ∀ (j : F →+* ℂ) (T : D.toAffine.Point), N • T = 0 → T ≠ 0 →
        let x := affineCoords E.toAffine (jetLabelPoint e T) false
        let y := affineCoords E.toAffine (jetLabelPoint e T) true
        ∀ i : Fin 3, ‖j (![x+E.b₂/12,2*y+E.a₁*x+E.a₃,b T] i)‖ ≤ 2*(C*N)^3 := by
  obtain ⟨S,hs⟩ := signed_period_family e₀ g₂ g₃ input
  obtain ⟨C,hc,bd⟩ := signed_finite_period_bounds S
  refine ⟨C,hc,?_⟩
  intro F _ _ _ _ k _ _ D N pos card E e
  let j₀ : F →+* ℂ := (Classical.choice (inferInstance : Nonempty (NumberField.InfinitePlace F))).embedding
  obtain ⟨L,_,π,ker,coord,surj⟩ := hs F j₀
  obtain ⟨b,law⟩ := jetModelSlope_periodPair D E e pos card j₀ L π ker coord surj
  refine ⟨b,law,?_⟩
  intro b' law' j
  obtain ⟨L',hl,π',ker',coord',surj'⟩ := hs F j
  exact signed_point_arch_fin D E e pos card j L' π' ker' coord' surj' b' law' hc (bd L' hl)
#print axioms signed_point_short_arch
end Q484.Height
