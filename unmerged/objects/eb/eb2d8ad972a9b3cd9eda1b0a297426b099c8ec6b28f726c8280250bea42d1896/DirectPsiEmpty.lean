import Q484.HeightFull.ChosenTotalIndex
import Q484.SignedFull.DirectPsiCutEval

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial
noncomputable section
variable {F K A I J : Type} [Field F] [CommRing K] [IsEmpty (MarkParam I J)]

private theorem emptyMarkIndex (t : MarkParam I J →₀ ℕ) : t = 0 := by
  ext i
  exact isEmptyElim i

theorem directPsiEmpty_coeff (P : ChosenTotalSeries I J A F)
    {h : ℕ} (hp : (PowerSeries.coeff h P).IsHomogeneous h) (hh : 0 < h) :
    PowerSeries.coeff h P = 0 := by
  ext t : 1
  rw [MvPolynomial.coeff_zero]
  change (PowerSeries.coeff h P).coeff t = 0
  by_contra ht
  have hd : t.degree = h := by
    rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
    exact hp ht
  rw [emptyMarkIndex t] at hd
  exact hh.ne (by simpa using hd)

theorem directPsiEmpty_layer (P : ChosenTotalSeries I J A F)
    {h : ℕ} (hp : (PowerSeries.coeff h P).IsHomogeneous h) (hh : 0 < h) (c : I → F) :
    chosenTotalMap c (PowerSeries.coeff h P) = 0 := by
  rw [directPsiEmpty_coeff P hp hh,map_zero]

theorem directPsiEmpty_cut (P : ChosenTotalSeries I J A F)
    (hp : ∀ h, (PowerSeries.coeff h P).IsHomogeneous h) (c : I → F) (cut : ℕ) :
    ∑ h ∈ Finset.range (cut+1), chosenTotalMap c (PowerSeries.coeff h P) =
      MvPolynomial.map C (chosenTotalCoeff P 0 0) := by
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos cut))
    (fun h _ hn => directPsiEmpty_layer P (hp h) (Nat.pos_of_ne_zero hn) c)]
  have he : PowerSeries.coeff 0 P = C (chosenTotalCoeff P 0 0) := by
    ext t : 1
    rw [emptyMarkIndex t]
    simp [coeff_C,chosenTotalCoeff]
  rw [he,chosenTotalMap,eval₂Hom_C]

theorem directPsiEmpty_eval [Fintype I] [Fintype J]
    (P : ChosenTotalSeries I J (ChosenGenerator I J) F)
    (hp : ∀ h, (PowerSeries.coeff h P).IsHomogeneous h) (c : I → F) (cut : ℕ)
    (φ : F →+* K) (z : MarkParam I J → K) (x : ChosenGenerator I J → K) :
    let q := chosenTotalCoeff P 0 0
    eval₂Hom (eval₂Hom φ z) x
      (∑ h ∈ Finset.range (cut+1), chosenTotalMap c (PowerSeries.coeff h P)) =
      ∑ m ∈ q.support,
        eval₂Hom φ (fun i => x (psiSplitEquiv I J (.inl i))) (psiMovingPoly q m) *
        eval₂Hom φ (fun i => x (psiSplitEquiv I J (.inr i))) (psiFixedPoly F m) := by
  intro q
  have he : (eval₂Hom (eval₂Hom φ z) x).comp (MvPolynomial.map C) = eval₂Hom φ x := by
    ext <;> simp
  rw [directPsiEmpty_cut P hp c cut,← RingHom.comp_apply,he]
  exact psiSplit_eval φ x q

#print axioms directPsiEmpty_layer
#print axioms directPsiEmpty_cut
#print axioms directPsiEmpty_eval
end
end Q484.Signed.Direct
