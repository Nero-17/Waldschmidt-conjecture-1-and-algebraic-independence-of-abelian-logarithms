import Q484.HeightFull.ActualPolarCoverFive
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
local notation "σ" => A.variety.hom

theorem polarPairInOfMem {D : (pullback σ σ).Opens} {P Q : A.pointsOver ℂ}
    (h : (lift P.toMul Q.toMul).left (⊥ : PrimeSpectrum ℂ) ∈ D) :
    polarPairIn (A := A) D P Q := by
  have inc : Set.range (lift P.toMul Q.toMul).left ⊆ Set.range D.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum ℂ) z ⊥]
    exact h
  exact ⟨_,IsOpenImmersion.lift_fac D.ι _ inc⟩

theorem polarPairInOfAxis {D L : (pullback σ σ).Opens} {P Q : A.pointsOver ℂ}
    (s : Γ(L.toScheme,⊤))
    (w : Spec (.of ℂ) ⟶ L.toScheme)
    (hw : w ≫ L.ι = (lift P.toMul Q.toMul).left)
    (hs : w.appTop s = 0)
    (axis : ∀ z : Spec (.of ℂ) ⟶ L.toScheme, z.appTop s = 0 →
       ∃ t : Spec (.of ℂ) ⟶ D.toScheme, t ≫ D.ι = z ≫ L.ι) :
    polarPairIn (A := A) D P Q := by
  obtain ⟨t,ht⟩ := axis w hs
  exact ⟨t,ht.trans hw⟩

theorem actualPolarCoverFiveJoin {I J : Type}
    (B : I → (pullback σ σ).Opens) (C : J → (pullback σ σ).Opens)
    (sec tan uvu vuu : I) (uuv vvv : J)
    (h₁ : ∀ P Q : A.pointsOver ℂ, P ≠ 0 → Q ≠ 0 → P + Q ≠ 0 →
       (lift P.toMul Q.toMul).left (⊥ : PrimeSpectrum ℂ) ∈ B sec ⊔ B tan)
    (h₂ : ∀ P : A.pointsOver ℂ, P ≠ 0 → polarPairIn (A := A) (B uvu) P 0)
    (h₃ : ∀ Q : A.pointsOver ℂ, Q ≠ 0 → polarPairIn (A := A) (B vuu) 0 Q)
    (h₄ : ∀ P Q : A.pointsOver ℂ, P ≠ 0 → Q ≠ 0 → P + Q = 0 →
      polarPairIn (A := A) (C uuv) P Q)
    (h₅ : polarPairIn (A := A) (C vvv) 0 0) :
    iSup (Sum.elim B C) = ⊤ := by
  refine actualPolarCoverFive (A := A) B C (actualPolarCoverFiveCases (A := A) B C ?_
    (fun P hp => ⟨uvu,h₂ P hp⟩) (fun Q hq => ⟨vuu,h₃ Q hq⟩)
    (fun P Q hp hq hs => ⟨uuv,h₄ P Q hp hq hs⟩) ⟨vvv,h₅⟩)
  intro P Q hp hq hs
  have h := h₁ P Q hp hq hs
  change _ ∈ B sec ∨ _ ∈ B tan at h
  rcases h with h | h
  · exact ⟨sec,polarPairInOfMem h⟩
  · exact ⟨tan,polarPairInOfMem h⟩

#print axioms actualPolarCoverFiveJoin
#print axioms polarPairInOfAxis
end
end Q484.HeightFull
