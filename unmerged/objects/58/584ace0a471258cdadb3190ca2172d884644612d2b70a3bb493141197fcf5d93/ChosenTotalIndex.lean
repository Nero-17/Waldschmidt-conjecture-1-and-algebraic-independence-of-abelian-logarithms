import Q484.HeightFull.ChosenPsiJet

namespace Q484.HeightGrid
open Q484.Crystal MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

variable {V A I J F : Type} [Field F]

def chosenTotalEquiv (t : V →₀ ℕ) :
    Fin t.degree ≃ (Σ i : ↥t.support, Fin (t i)) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort]
    rfl)

def chosenTotalIndex [Nonempty V] (h : ℕ) (t : V →₀ ℕ) (j : Fin h) : V :=
  if he : t.degree = h then (chosenTotalEquiv t (Fin.cast he.symm j)).1
  else Classical.arbitrary V

theorem chosenTotalProd [Nonempty V] {R : Type} [CommMonoid R]
    {h : ℕ} (t : V →₀ ℕ) (ht : t.degree = h) (w : V → R) :
    (∏ j, w (chosenTotalIndex h t j)) = t.prod (fun i n => w i ^ n) := by
  subst h
  simp only [chosenTotalIndex,dif_pos rfl,Fin.cast_refl,dif_pos True.intro,id_eq]
  rw [Equiv.prod_comp (chosenTotalEquiv t) (fun i => w i.1.val),Fintype.prod_sigma]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finsupp.prod]
  exact Finset.prod_coe_sort t.support (fun i => w i ^ t i)

abbrev ChosenTotalSeries (I J A F : Type) [Field F] :=
  PowerSeries (MvPolynomial (MarkParam I J) (MvPolynomial A F))

def chosenTotalTerms (P : ChosenTotalSeries I J A F) (h : ℕ) :=
  (PowerSeries.coeff h P).support

def chosenTotalCoeff (P : ChosenTotalSeries I J A F) (h : ℕ) (t : MarkParam I J →₀ ℕ) :=
  (PowerSeries.coeff h P).coeff t

def chosenTotalMap (c : I → F) :
    MvPolynomial (MarkParam I J) (MvPolynomial A F) →+*
      MvPolynomial A (MvPolynomial (MarkParam I J) F) :=
  eval₂Hom (MvPolynomial.map C) (fun j => C (smallCoordinate c j))

theorem chosenTotalCut [Nonempty (MarkParam I J)] (P : ChosenTotalSeries I J A F)
    (hp : ∀ h, (PowerSeries.coeff h P).IsHomogeneous h) (c : I → F) (cut : ℕ) :
    chosenPsiCut (chosenTotalTerms P) (chosenTotalCoeff P) chosenTotalIndex c cut =
      ∑ h ∈ Finset.range (cut+1), chosenTotalMap c (PowerSeries.coeff h P) := by
  unfold chosenPsiCut
  refine Finset.sum_congr rfl fun h _ => ?_
  conv_rhs => rw [(PowerSeries.coeff h P).as_sum,map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hd : t.degree = h := by
    rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
    exact hp h (mem_support_iff.mp ht)
  rw [chosenTotalProd t hd]
  unfold chosenTotalMap chosenTotalCoeff
  rw [eval₂Hom_monomial]
  rw [mul_comm]
  simp only [Finsupp.prod,map_prod,map_pow]

#print axioms chosenTotalProd
#print axioms chosenTotalCut
end
end Q484.HeightGrid
