import N5TwoBoxCouplings

namespace Q484.Tensor
open Module
open scoped Classical
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 8192

private theorem n5WeightedDiffBound {E I : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (f : I → Module.End ℂ E) (c : I → ℂ)
    (d : I → ℕ) (h : ∀ i, finrank ℂ (LinearMap.range (f i)) ≤ d i)
    (S : Finset I) :
    finrank ℂ (LinearMap.range (∑ i ∈ S, c i • f i)) ≤ ∑ i ∈ S, d i := by
  induction S using Finset.induction_on with
  | empty =>
    have hz : LinearMap.range (0 : Module.End ℂ E) = ⊥ := LinearMap.range_eq_bot.2 rfl
    simp only [Finset.sum_empty]
    exact (Submodule.finrank_mono hz.le).trans (by simp)
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add ?_ ih))
    refine le_trans (Submodule.finrank_mono ?_) (h i)
    rintro _ ⟨x,rfl⟩
    exact ⟨c i • x, by simp⟩

/-- Q484Recovery104 → N5Precision: apply at each corrected station before
the ordered product estimate. Replace hword by Recovery100 specialized
to the same restricted physical letters. false and true index the two systems. -/
theorem n5CorrectedAmbientStationDifference
    {X W R V L Label Shift : Type} {N : ℕ}
    [Fintype R] [Fintype X] [Fintype W]
    (T : Bool → V → Matrix X X ℂ) (u : Bool → L → (R → Fin N) → W → V)
    (l : Bool → Bool → L) (box : R → Fin N → Label) (chosen : R → Label)
    (M : Bool → R → Shift → Matrix (Fin N) (Fin N) ℂ)
    (budget s : ℕ) (count : Fin s → ℕ) (hn : ∀ i, count i ≤ 3 * budget)
    (word : ∀ i, Fin (count i) → List (Bool ⊕ (R × Shift)))
    (weight : ∀ i, Fin (count i) → ℂ)
    (D : Bool → Fin s → Module.End ℂ (N5Product X W R (Fin N) → ℂ)) :
    let B := n5CommonBox X W box chosen
    let C := fun t b => (n5InnerBoxLetter (T t) (u t) (l t) b).mulVecLin
    let S := fun t r a => (n5Lift X W r (M t r a)).mulVecLin
    ∀ (hc : ∀ t b, ∀ x ∈ B, C t b x ∈ B)
      (hs : ∀ t r a, ∀ x ∈ B, S t r a x ∈ B),
    let c := fun t b => restrictBox1720 B (C t b) (hc t b)
    let p := fun t r a => restrictBox1720 B (S t r a) (hs t r a)
    let letter := fun t => Sum.elim (c t) (fun z : R × Shift => p t z.1 z.2)
    let loss := fun z => finrank ℂ (LinearMap.range (letter false z - letter true z))
    let F := fun t i j => boxWord1712 B (c t) (p t) (word i j)
    let G := fun t i j => weight i j •
      ((word i j).map (Sum.elim (C t) (fun z => S t z.1 z.2))).prod
    let A := fun t i => D t i + ∑ j, G t i j
    let H := fun i => ∑ j, weight i j • (F false i j - F true i j)
    ∀ (_hword : ∀ i j, finrank ℂ (LinearMap.range (F false i j - F true i j)) ≤
      ((word i j).map loss).sum), ∀ i,
      (A false i - A true i).comp B.subtype =
        (D false i - D true i).comp B.subtype + B.subtype.comp (H i) ∧
      finrank ℂ (LinearMap.range ((A false i - A true i).comp B.subtype)) ≤
        finrank ℂ (LinearMap.range ((D false i - D true i).comp B.subtype)) +
          ∑ j, ((word i j).map loss).sum := by
  intro B C S hc hs c p letter loss F G A H hword i
  have lift (t : Bool) (j : Fin (count i)) (x : B) :
      G t i j (B.subtype x) = B.subtype ((weight i j • F t i j) x) := by
    obtain ⟨_,_,inner,outer,_⟩ :=
      n5AmbientStationCorrection B (C t) (S t) (hc t) (hs t) budget s count hn word weight (D t)
    exact DFunLike.congr_fun ((outer i j).symm.trans (inner i j)) x
  have eq : (A false i - A true i).comp B.subtype =
      (D false i - D true i).comp B.subtype + B.subtype.comp (H i) := by
    apply LinearMap.ext
    intro x
    simp only [A,H,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.add_apply,
      LinearMap.sum_apply,lift,LinearMap.smul_apply,smul_sub,map_sum,map_sub,
      Finset.sum_sub_distrib]
    abel
  refine ⟨eq,?_⟩
  rw [eq]
  refine (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add le_rfl ?_))
  rw [LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans
    (n5WeightedDiffBound (fun j => F false i j - F true i j) (weight i)
      (fun j => ((word i j).map loss).sum) (hword i) Finset.univ)

#print axioms n5CorrectedAmbientStationDifference
end Q484.Tensor
