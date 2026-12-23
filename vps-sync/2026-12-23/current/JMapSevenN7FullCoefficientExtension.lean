import JMapSevenN7FullChartContractionRadius
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 8192

private theorem fullQuotientAway7 {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (t : R) [IsLocalization.Away t S] (C : Ideal R) (D : Ideal S)
    (h : C = D.comap (algebraMap R S)) :
    C.map (algebraMap R S) = D ∧
    ∃ θ : Localization.Away (Ideal.Quotient.mk C t) ≃+* (S ⧸ D),
      ∀ r : R, θ (algebraMap (R ⧸ C) (Localization.Away (Ideal.Quotient.mk C t)) (Ideal.Quotient.mk C r)) =
        Ideal.Quotient.mk D (algebraMap R S r) := by
  have hm : C.map (algebraMap R S) = D := by
    rw [h]
    exact IsLocalization.map_under (Submonoid.powers t) S D
  refine ⟨hm,?_⟩
  clear h
  subst D
  let J := C.map (algebraMap R S)
  have loc : IsLocalization ((Submonoid.powers t).map (Ideal.Quotient.mk C)) (S ⧸ J) :=
    inferInstanceAs (IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ C) (Submonoid.powers t))
      (S ⧸ C.map (algebraMap R S)))
  rw [Submonoid.map_powers] at loc
  letI : IsLocalization (Submonoid.powers (Ideal.Quotient.mk C t)) (S ⧸ J) := loc
  let e := IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk C t))
    (Localization.Away (Ideal.Quotient.mk C t)) (S ⧸ J)
  exact ⟨e.toRingEquiv,fun r => e.commutes (Ideal.Quotient.mk C r)⟩

private theorem fullDvrAway7 {F O : Type} [Field F] [CommRing O] [IsDomain O]
    [Algebra O F] [IsDiscreteValuationRing O] (π : O) (hirr : Irreducible π)
    (inj : Function.Injective (algebraMap O F))
    (cover : ∀ x : F, (∃ a : O, algebraMap O F a = x) ∨
      (∃ b : O, algebraMap O F b = x⁻¹)) : IsLocalization.Away π F := by
  apply IsLocalization.Away.mk (S := F) π
  · apply isUnit_iff_ne_zero.mpr
    exact fun h => hirr.ne_zero (inj (h.trans (map_zero (algebraMap O F)).symm))
  · intro x
    rcases cover x with ⟨a,ha⟩ | ⟨b,hb⟩
    · exact ⟨0,a,by rw [pow_zero,mul_one,ha]⟩
    by_cases hz : x = 0
    · exact ⟨0,0,by simp [hz]⟩
    have hn : b ≠ 0 := fun h => inv_ne_zero hz (hb.symm.trans (by rw [h,map_zero]))
    obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hn hirr
    refine ⟨n,u.val,?_⟩
    rw [← map_pow, ← hu, map_mul, hb, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  · intro a b h
    exact ⟨0,by rw [inj h]⟩

/-- Track two families of elements through a quotient and localization,
before specializing the rings to multivariate polynomials. -/
def N7AwayComparison {R S O I : Type} [CommRing R] [CommRing S]
    (up : R →+* S) (C : Ideal R) (D : Ideal S) (t : R)
    (c : O → R) (d : O → S) (x : I → R) (y : I → S) : Prop :=
  let m := algebraMap (R ⧸ C) (Localization.Away (Ideal.Quotient.mk C t))
  C.map up = D ∧
  ∃ θ : Localization.Away (Ideal.Quotient.mk C t) ≃+* (S ⧸ D),
    (∀ q : R, θ (m (Ideal.Quotient.mk C q)) = Ideal.Quotient.mk D (up q)) ∧
    (∀ a : O, θ (m (Ideal.Quotient.mk C (c a))) = Ideal.Quotient.mk D (d a)) ∧
    ∀ k : I, θ (m (Ideal.Quotient.mk C (x k))) = Ideal.Quotient.mk D (y k)

private theorem compareAway7 {R S O I : Type} [CommRing R] [CommRing S] [Algebra R S]
    (t : R) [IsLocalization.Away t S] (C : Ideal R) (D : Ideal S)
    (c : O → R) (d : O → S) (x : I → R) (y : I → S)
    (h : C = D.comap (algebraMap R S))
    (hc : ∀ a, algebraMap R S (c a) = d a)
    (hx : ∀ k, algebraMap R S (x k) = y k) :
    N7AwayComparison (algebraMap R S) C D t c d x y := by
  obtain ⟨hm,θ,hθ⟩ := fullQuotientAway7 t C D h
  exact ⟨hm,θ,hθ,
    fun a => (hθ (c a)).trans (congrArg (Ideal.Quotient.mk D) (hc a)),
    fun k => (hθ (x k)).trans (congrArg (Ideal.Quotient.mk D) (hx k))⟩

def N7CoefficientAgreement {O F I : Type} [CommRing O] [CommRing F] [Algebra O F]
    (π : O) (C : Ideal (MvPolynomial I O)) (D : Ideal (MvPolynomial I F)) : Prop :=
  N7AwayComparison (O := O) (I := I) (MvPolynomial.map (algebraMap O F)) C D
    (MvPolynomial.C π) MvPolynomial.C (fun a => MvPolynomial.C (algebraMap O F a))
    MvPolynomial.X MvPolynomial.X

private theorem polyAway7 {O F I : Type} [CommRing O] [CommRing F] [Algebra O F]
    (π : O) [IsLocalization.Away π F] (C : Ideal (MvPolynomial I O))
    (D : Ideal (MvPolynomial I F))
    (h : C = D.comap (MvPolynomial.map (algebraMap O F))) :
    N7CoefficientAgreement π C D := by
  letI : Algebra (MvPolynomial I O) (MvPolynomial I F) :=
    MvPolynomial.algebraMvPolynomial (R := O) (S := F) (σ := I)
  have loc := MvPolynomial.isLocalization (σ := I) (Submonoid.powers π) F
  rw [Submonoid.map_powers] at loc
  letI : IsLocalization.Away (MvPolynomial.C (σ := I) π) (MvPolynomial I F) := loc
  exact compareAway7 (R := MvPolynomial I O) (S := MvPolynomial I F) (O := O) (I := I)
    (MvPolynomial.C π) C D MvPolynomial.C (fun a => MvPolynomial.C (algebraMap O F a))
    MvPolynomial.X MvPolynomial.X h
    (MvPolynomial.map_C (σ := I) (algebraMap O F)) (MvPolynomial.map_X (algebraMap O F))

private theorem coefficientContraction7 {O F I E : Type}
    [CommRing O] [CommRing F] [NontriviallyNormedField E] [Algebra O F]
    (g : F →+* E) (T : Set (I → E)) :
    n7FullChartKernel (g.comp (algebraMap O F)) T =
      (n7FullChartKernel g T).comap (MvPolynomial.map (algebraMap O F)) := by
  apply Ideal.ext
  intro q
  rw [Ideal.mem_comap]
  unfold n7FullChartKernel
  simp only [Ideal.mem_iInf,RingHom.mem_ker]
  refine forall_congr' fun v => ?_
  exact (congrArg (fun x : E => x = 0)
    (MvPolynomial.eval₂Hom_map_hom (algebraMap O F) v.val g q).symm).to_iff

private theorem coefficientAllPoints7 {O F I E : Type}
    [CommRing O] [CommRing F] [NontriviallyNormedField E] [Algebra O F]
    (π : O) [IsLocalization.Away π F] (g : F →+* E) (T : Set (I → E)) :
    N7CoefficientAgreement π (n7FullChartKernel (g.comp (algebraMap O F)) T)
      (n7FullChartKernel g T) :=
  polyAway7 (O := O) (F := F) (I := I) π _ _ (coefficientContraction7 (O := O) g T)

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

private theorem integerAway7 (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    (π : n7_integer_ring M) (hirr : Irreducible π) : IsLocalization.Away π M := by
  let O := n7_integer_ring M
  letI : IsDiscreteValuationRing O := n7_integer_dvr M
  exact fullDvrAway7 (O := ↥O) (F := ↥M) π hirr
    (fun _ _ h => Subtype.ext h) (by
      intro x
      by_cases hx : ‖x‖ ≤ 1
      · exact Or.inl ⟨⟨x,hx⟩,rfl⟩
      · have hInv : ‖x⁻¹‖ ≤ 1 := by
          rw [norm_inv]
          exact inv_le_one_of_one_le₀ (le_of_not_ge hx)
        exact Or.inr ⟨⟨x⁻¹,hInv⟩,rfl⟩)

theorem n7FullCoefficientExtension {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (_hproj : f ≫ projection I K = A.variety.hom) (j : I) :
    let O := n7_integer_ring M
    let coeffMap := (valuationSubring p L).subtype.comp (n7_integer_map M)
    let T := {v : I → L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, v k = affineCoord (Q.toMul.left ≫ f) j h k}
    let C := n7FullChartKernel coeffMap T
    let D := n7FullChartKernel (algebraMap M L) T
    N7CoefficientAgreement (O := ↥O) (F := ↥M) π C D := by
  intro O coeffMap T C D
  letI : IsLocalization.Away π M := integerAway7 M π hirr
  have scalar : coeffMap = (algebraMap M L).comp (algebraMap O M) := by
    exact RingHom.ext (fun _ => rfl)
  unfold C
  rw [scalar]
  exact coefficientAllPoints7 (O := ↥O) (F := ↥M) (I := I) π (algebraMap M L) T

#print axioms N7AwayComparison
#print axioms N7CoefficientAgreement
#print axioms n7FullCoefficientExtension
end
end Q484.PackSeven
