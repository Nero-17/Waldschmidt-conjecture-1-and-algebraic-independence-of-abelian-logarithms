import Q484.HeightFull.Rank61SinglePsiLocal
namespace Q484.HeightGrid
open Q484.Mixed Q484.Readout Q484.Height Q484.Crystal MvPolynomial NumberField IsDedekindDomain Q484.Local Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 3000000

theorem rank61SinglePsiPlaces {I J A T F S Y Base : Type} [Field F] [NumberField F] [Fintype A]
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Fintype S] [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    [Field Base] [NumberField Base] [Algebra Base F]
    {d D : ℕ} (f : Fin D ≃ Col I J) (e : Fin d ≃ SingleCol I J)
    (row col : J → I) (W : Col I J → A → MvPolynomial A F)
    (point : Y → A → F) (terms : S → ℕ → Finset T) (q : S → ℕ → T → MvPolynomial A F)
    (index : S → ∀ h, T → Fin h → MarkParam I J) (c : I → F) (cut order : ℕ)
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] [Nonempty ↥(primesOverFinset place (𝓞 F))] (R cost recv arch : ℝ) :
    let entry := fun u y l m => (jetCut
      ((chosenPsiSeries f row col W (point y) (terms u) (q u) (index u) l).layer c) cut).coeff m
    jetRowCosts p place order entry R 0 cost recv arch →
    ∃ (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ) (budget height : ℝ),
      (∀ v, 0 ≤ b v) ∧ (∀ v, 0 ≤ a v) ∧ budget * Real.log 2 ≤ cost ∧ (2:ℝ)^height ≤ (2:ℝ)^recv ∧
      (∀ w, (2:ℝ)^a w ≤ (2:ℝ)^arch) ∧
      (∀ s, coefficientCost s b a ≤ budget) ∧
      (∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost p height (FinitePlace.mk (vPrime (NeZero.ne place) v))) ∧
      ∀ (u : S) y (k : Fin d → ℕ), (∑ j, k j) ≤ order → ∀ m,
        let val := (rank61SingleSymbolic f e row col W (point y)
          (chosenPsiCut (terms u) (q u) (index u) c cut) k).coeff m
        let labels := (rank61Labels D (∑ j, k j)).filter (fun l => rank61Push (e.symm ∘ collapseCol ∘ f) l = k)
        (∀ v : FinitePlace F, v val ≤ (2:ℝ)^b v) ∧
        (∀ v : InfinitePlace F, ‖v.embedding val‖ ≤ (labels.card:ℝ) * (2:ℝ)^a v) := by
  intro entry h
  obtain ⟨sample,t,B,bad,bad',H,b,a,A,budget,height,amax,hs,_,_,hf,ha,_,_,_,reg,reg',hA,_,hb₀,ha₀,
    hb,hr,hmax,hcost,hrecv,harch⟩ := h
  obtain ⟨z,hz⟩ := hs
  have good (U : Finset Y) (hU : ∀ x, (sample.filter fun y => x+y ∈ U).card ≤ 0) (y : Y) : y ∉ U := by
    intro hy
    have hmem : z ∈ sample.filter (fun t => y-z+t ∈ U) := Finset.mem_filter.mpr ⟨hz,by simpa using hy⟩
    exact (Nat.not_lt_of_ge (hU (y-z))) (Finset.card_pos.mpr ⟨z,hmem⟩)
  simp only [Nat.cast_zero,pow_zero,Real.log_one,zero_div,add_zero,mul_one,zero_mul] at hcost hrecv harch
  refine ⟨b,a,budget,height,hb₀,ha₀,?_,(le_max_right _ _).trans hrecv,?_,hb,hr,?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))) hcost
    exact (le_add_of_nonneg_left (Nat.cast_nonneg B)).trans (le_add_of_nonneg_right hA)
  · intro w
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (hmax w)).trans harch
  intro u y k hk m val labels
  have localBound (v : FinitePlace F) (w : InfinitePlace F) :=
    rank61SinglePsiLocal f e row col W (point y) (terms u) (q u) (index u) c cut k m
      (b v) (a w) v w.embedding
      (fun l hl => reg v u y (good _ (hf v) y) l (hl.trans_le hk) m)
      (fun l hl => reg' w u y (good _ (ha w) y) l (hl.trans_le hk) m)
  exact ⟨fun v => (localBound v (Classical.arbitrary _)).1,fun w => (localBound (FinitePlace.mk (vPrime (NeZero.ne place) (Classical.arbitrary ↥(primesOverFinset place (𝓞 F))))) w).2⟩

#print axioms rank61SinglePsiPlaces
end Q484.HeightGrid