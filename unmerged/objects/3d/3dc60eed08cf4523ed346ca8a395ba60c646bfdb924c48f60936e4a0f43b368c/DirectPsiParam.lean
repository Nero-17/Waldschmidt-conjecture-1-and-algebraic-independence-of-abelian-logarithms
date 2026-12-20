import Q484.HeightFull.ChosenPsiJet
import Q484.SignedFull.DirectFinalJetMarkedAffine

namespace Q484.Signed.Direct
open MvPolynomial Q484.HeightGrid Q484.Crystal
noncomputable section
variable {I J S F K : Type} [Field F] [Field K] {h : ℕ}

def directPsiParam (s : I → F) : MarkParam I J → MvPolynomial (MarkIndex I J) F :=
  Sum.elim X (fun i => X (.inl (i,1)) + C (s i)⁻¹)

theorem directPsiParam_degree (s : I → F) (i : MarkParam I J) :
    (directPsiParam s i).totalDegree ≤ 1 := by
  cases i with
  | inl j => simp [directPsiParam]
  | inr j => exact (totalDegree_add _ _).trans (by simp)

theorem directPsiParam_eval (s : I → F) (φ : F →+* K) (m : MarkIndex I J → K)
    (i : MarkParam I J) :
    eval₂Hom φ m (directPsiParam s i) =
      Sum.elim m (fun j => m (.inl (j,1)) + (φ (s j))⁻¹) i := by
  cases i <;> simp [directPsiParam]

theorem directPsiParam_true (s : I → F) (φ : F →+* K) (m : MarkIndex I J → K)
    (χ : I → K) (ht : ∀ i, m (.inl (i,1)) = χ i - (φ (s i))⁻¹)
    (P : MvPolynomial (MarkParam I J) F) :
    eval₂Hom φ m (aeval (directPsiParam s) P) = eval₂Hom φ (Sum.elim m χ) P := by
  have eq : (eval₂Hom φ m).comp (aeval (directPsiParam s)).toRingHom =
      eval₂Hom φ (Sum.elim m χ) := by
    ext i
    · simp
    · simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X,
        directPsiParam_eval]
      cases i <;> simp [ht]
  exact DFunLike.congr_fun eq P

theorem directPsiParam_marked (s : I → F) (i : I) :
    rename (Sum.inl : MarkIndex I J → FinalParam I J S) (directPsiParam s (.inr i)) =
      finalJetMarkedChi s i ∧
    rename (Sum.inl : MarkIndex I J → FinalParam I J S) (directPsiParam s (.inl (.inl (i,0)))) =
      finalJetMarkedQ F i := by
  simp [directPsiParam,finalJetMarkedChi,finalJetMarkedQ]

def directPsiFactor (c : I → F) (idx : Fin h → MarkParam I J) : MvPolynomial (MarkIndex I J) F :=
  ∏ j, Sum.elim X (C ∘ c) (idx j)

theorem directPsiFactor_eq (s c : I → F) (idx : Fin h → MarkParam I J) :
    aeval (directPsiParam s) (∏ j, smallCoordinate c (idx j)) = directPsiFactor c idx := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases idx j <;> simp [smallCoordinate,directPsiParam]

theorem directPsiFactor_degree (c : I → F) (idx : Fin h → MarkParam I J) :
    (directPsiFactor c idx).totalDegree ≤ h := by
  unfold directPsiFactor
  refine (totalDegree_finsetProd _ _).trans ?_
  have he (j : Fin h) : (Sum.elim X (C ∘ c) (idx j) : MvPolynomial (MarkIndex I J) F).totalDegree ≤ 1 := by
    cases idx j <;> simp
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)

theorem directPsiFactor_eval {L : Type} [CommRing L] (c : I → F) (idx : Fin h → MarkParam I J)
    (φ : F →+* L) (m : MarkIndex I J → L) :
    eval₂Hom φ m (directPsiFactor c idx) = ∏ j, Sum.elim m (φ ∘ c) (idx j) := by
  rw [directPsiFactor,map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases idx j <;> simp

#print axioms directPsiParam_true
#print axioms directPsiFactor_eq
#print axioms directPsiFactor_degree
#print axioms directPsiFactor_eval
end
end Q484.Signed.Direct
