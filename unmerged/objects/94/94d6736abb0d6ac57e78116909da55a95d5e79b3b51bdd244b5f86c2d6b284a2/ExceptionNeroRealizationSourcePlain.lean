import Q484.Crystal.ExceptionNeroRealizationSourceSequence
import Q484.Crystal.ExceptionNeroRealizationSourcePointFinite
import Q484.Crystal.ExceptionNeroRealizationSourceJoinedPoint
import Q484.Crystal.ExceptionNeroRealizationSourceCycloData
import Q484.Crystal.ExceptionNeroRealizationSourceTower
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
open Q484.Geometry Q484.Readout Q484.Division Q484.Height Q484.JointCrystal
open Q484.Quant Q484.Mixed Q484.OneEquation Q484.Scales Filter WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

theorem sourcePlainTower {K L I : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    [IsAlgClosed L] [CharZero L] [DecidableEq L] [IsGalois K L]
    [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    {W : I × Fin 4 → WeierstrassCurve.Affine K}
    [Fintype I] (b : ∀ a, CurveBetti (W a) L)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (good : ∀ a, ∀ n : ℕ, 0 < n → ∀ D : IntermediateField K L, ∀ [NumberField D],
      D = IntermediateField.fixedField
        (markedStabilizer K L n (0 : Point ((W a).baseChange L))) →
        unramifiedOutside K D (S ∪ n.primeFactors))
    (hFW : ∀ (M : Type) [Field M] [NumberField M] [Algebra K M] (T : Finset ℕ),
      fwDifferentBound K M T)
    {m D : ℕ → ℕ} (scale : PaperScale m D) (k : ℕ)
    (imag : K) (himag : imag^2 = -1) :
    ∃ F : ℕ → IntermediateField K L, ∃ _nf : ∀ r, NumberField (F r),
      ∃ _fin : ∀ r, FiniteDimensional K (F r), ∃ _norm : ∀ r, Normal K (F r),
      ∃ i : K, i ^ 2 = -1 ∧ ∀ᶠ r in atTop,
        m r ^ k ≠ 0 ∧
        (∀ gal : L ≃ₐ[K] L, gal.restrictNormal (F r) = 1 →
          ∀ a, ∀ x : killedBy (m r ^ k) (Point ((W a).baseChange L)), gal • x.val = x.val) ∧
        (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤ (m r : ℝ)^(k*((1 + 4 * Fintype.card (I × Fin 4))+1)+1) ∧
        ∃ emb : F r →ₐ[K] ℂ, (∀ x : F r, emb x = algebraMap L ℂ (x : L)) ∧
          emb (algebraMap K (F r) i) = Complex.I ∧
          ∀ [NeZero (m r ^ k)], ∃ ζ : F r, emb ζ = ZMod.stdAddChar (1 : ZMod (m r ^ k)) ∧
            ζ ^ (m r ^ k) = 1 := by
  apply sourceLevelSequence (W := W) S (1 + 4 * Fintype.card (I × Fin 4)) _ scale k imag himag
  intro n hn
  let C := neroCycloKernel K L n
  let G := C ⊓ ⨅ a, markedStabilizer K L n (0 : Point ((W a).baseChange L))
  let F := IntermediateField.fixedField G
  have ch := neroCycloField K L hn
  have hh := sourcePointFinite b C n hn.ne' (by simpa [C] using ch)
  haveI : FiniteDimensional K F := hh.1
  haveI : Normal K F := hh.2.1
  haveI : NumberField F := by
    haveI : FiniteDimensional ℚ F := Module.Finite.trans K F
    constructor
  haveI : IsGalois K F := by constructor
  refine ⟨F,inferInstance,inferInstance,inferInstance,?_,?_,?_⟩
  · intro gal hgal a x
    have hg : gal ∈ F.fixingSubgroup := by
      apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
      intro z hz
      have h := gal.restrictNormal_commutes F (⟨z,hz⟩ : F)
      rw [hgal] at h
      exact h.symm
    have e : F.fixingSubgroup = G := hh.2.2.1
    have hg' : gal ∈ G := by rwa [← e]
    have ha := Subgroup.mem_iInf.mp hg'.2 a
    exact (mem_markedStabilizer.mp ha) x.val (by rw [smul_zero]; exact x.property)
  · have hu := sourceJoinedPointUnramified W b n hn.ne' S good C
      (sourceCycloData K L n hn.ne' S) F rfl
    exact division_bound_of_unramified K F S n _ hn hh.2.2.2 inferInstance hS hu (hFW F _)
  · exact sourceRootDescent K L n G inf_le_left

#print axioms sourcePlainTower
end Q484.Crystal.NeroFirstCopy

