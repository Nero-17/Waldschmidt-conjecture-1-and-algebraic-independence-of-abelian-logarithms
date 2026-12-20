import Q484.SignedFull.DirectPsiManyCoordLong
import Q484.CrystalFull.TransportActualChange

namespace Q484.Signed.Direct
open Q484.Height Q484.HeightFull Q484.Crystal WeierstrassCurve
open scoped Classical PeriodPair
set_option maxHeartbeats 2400000
noncomputable section

def psiShortChange (W : WeierstrassCurve ℂ) : VariableChange ℂ :=
  ⟨1,-W.b₂/12,-W.a₁/2,W.a₁*W.b₂/24-W.a₃/2⟩

theorem psiShortChange_eq (W : WeierstrassCurve ℂ) :
    psiShortChange W • W = markedShort (W.c₄/12) (W.c₆/216) := by
  ext <;> simp [psiShortChange,variableChange_def,markedShort,c₄,c₆,b₂,b₄,b₆] <;> ring

theorem psiManyCoord_period (W : WeierstrassCurve ℂ) [W.IsElliptic] (L : PeriodPair)
    (h : SignedPointPeriod (markedShort (W.c₄/12) (W.c₆/216)) L) :
    SignedPointPeriod W L := by
  rw [← psiShortChange_eq] at h
  obtain ⟨e,he,_,_⟩ := transport_actual_change W (psiShortChange W)
  obtain ⟨π,ker,coord,surj⟩ := h
  refine ⟨e.symm.toAddMonoidHom.comp π,fun z => ?_,?_,e.symm.surjective.comp surj⟩
  · change e.symm (π z) = 0 ↔ _
    rw [← ker z,← map_zero e.symm,e.symm.injective.eq_iff]
  intro z hz
  have hn : e.symm (π z) ≠ 0 := fun hh => hz ((ker z).mp (e.symm.injective (hh.trans (map_zero e.symm).symm)))
  have hc := coord z hz
  rw [← e.apply_symm_apply (π z),he] at hc
  change _ = affineCoords W.toAffine (e.symm (π z)) false + _ ∧
    _ = 2*affineCoords W.toAffine (e.symm (π z)) true + W.a₁*affineCoords W.toAffine (e.symm (π z)) false + W.a₃
  generalize e.symm (π z) = P at hn hc ⊢
  cases P with
  | zero => exact (hn rfl).elim
  | some x y hxy =>
    rw [hc.1,hc.2]
    simp [traceChangePoint,traceChangeX,traceChangeY,affineCoords,psiShortChange,variableChange_def,b₂]
    <;> ring_nf <;> simp

open Q484.Geometry CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj

theorem psiManyCoord_period_input {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (e₀ : A.variety.left ⟶ space (Fin 3) K)
    (W : WeierstrassCurve K) [W.IsElliptic] [(markedShort (W.c₄/12) (W.c₆/216)).IsElliptic]
    (σ : K →+* ℂ)
    (input : letI := σ.toAlgebra
             letI := vectorArchShortElliptic (W.c₄/12) (W.c₆/216) σ
             VectorArchInput (A:=A) e₀ (markedShort (W.c₄/12) (W.c₆/216))) :
    ∃ L, SignedPointPeriod (W.map σ) L := by
  obtain ⟨L,h⟩ := signed_period_input e₀ _ _ σ input
  refine ⟨L,psiManyCoord_period (W.map σ) L ?_⟩
  have he : (markedShort (W.c₄/12) (W.c₆/216)).map σ =
      markedShort ((W.map σ).c₄/12) ((W.map σ).c₆/216) := by
    ext <;> simp [markedShort,WeierstrassCurve.map,c₄,c₆,b₂,b₄,b₆,map_div₀,map_ofNat]
  rwa [he] at h

#print axioms psiManyCoord_period
#print axioms psiManyCoord_period_input
end
end Q484.Signed.Direct


