import Q484.MixedFull.MarkedSynchronousSample
import Q484.ReceivingFull.MixedGauss

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.ReceivingFull Q484.Division Q484.Smooth
open Q484.Spread Q484.Arch Q484.Main
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

variable {dim n l N : ℕ} [NeZero N] {T ρ U K F : Type} [Fintype T] [DecidableEq T]
    [Field K] [Field F] [NumberField F] [Algebra K F] [Fintype ρ]
    {V : AbelianVariety K} {E : VectorExtension V} {base : fieldSource K ⟶ E.total}
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (C : RegularChart E.total base ρ)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (Q : vectorPoints E T F)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hl : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))

local notation "Y" => FullGrid (Fin n ⊕ T) N

include hl in
theorem trueVectorProject (y : Y) (R : E.ambientPoints F → Prop)
    (hr : ∀ a : Option T, chartKeep C (if a.isSome then 0 else Q.1) pureLabel (mixedHeightProj a y) →
      ∀ j, R (gridBlock (if a.isSome then 0 else Q.1) pureLabel (mixedHeightProj a y) j)) :
    let Z := fun i : Option (Fin dim) => (gridBlock Q label y (i.map e)).1
    mixedKeep C Z → ∀ i, R (Z i) := by
  intro Z hy i
  let f : Option T → Option (Fin n) → Option (Fin dim) := fun a j =>
    (match j with
     | none => a.map Sum.inr
     | some k => some (Sum.inl k)).map e.symm
  have eq (a : Option T) (j : Option (Fin n)) :
      gridBlock (if a.isSome then 0 else Q.1) pureLabel (mixedHeightProj a y) j = Z (f a j) := by
    cases j with
    | none => cases a <;> simp [f,Z,gridBlock,mixedHeightProj,hl]
    | some k => simp [f,Z,gridBlock,mixedHeightProj,hl]
  have covers : ∃ a j, f a j = i := by
    cases i with
    | none => exact ⟨none,none,rfl⟩
    | some u =>
      rcases hu : e u with k | v
      · exact ⟨none,some k,congrArg some ((congrArg e.symm hu.symm).trans (e.symm_apply_apply u))⟩
      · exact ⟨some v,none,congrArg some ((congrArg e.symm hu.symm).trans (e.symm_apply_apply u))⟩
  obtain ⟨a,j,rfl⟩ := covers
  rw [← eq]
  exact hr a (fun r => by rw [eq]; exact hy _) j

theorem trueVectorGauss (v : FinitePlace F) (x : F) (Z : Option (Fin dim) → E.ambientPoints F)
    {δ H M : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (hH : 1 ≤ H) (hx : v x ≤ H)
    (hb : ∀ (keep : mixedKeep C Z) j t (m : Fin n → ℕ),
      v (sectionJet C D (Z j) (keep j) (C.coord t) m) * δ^(∑ i, m i) ≤ H)
    (q : MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (hq : ∀ m, v (q.coeff m) ≤ M) {J d : ℕ} (hdeg : q.totalDegree ≤ d)
    (k : Fin l → ℕ) (hk : (∑ i, k i) ≤ J) :
    v (letterCoeff q (mixedCoordinates e h C D x Z) k) ≤ M * H^d / δ^J := by
  let σ := (WithAbs.equiv v.val).symm.toRingHom
  have ultra : ∀ a b : WithAbs v.val, ‖a+b‖ ≤ max ‖a‖ ‖b‖ :=
    fun a b => map_add_le_max v (WithAbs.equiv v.val a) (WithAbs.equiv v.val b)
  have h0 := zero_le_one.trans hH
  have hc : ∀ u k, ‖σ (mixedCoordinates e h C D x Z u k)‖ * δ^(∑ i, k i) ≤ H := by
    intro u j
    by_cases keep : mixedKeep C Z
    · cases u with
      | inl t =>
        rw [mixedCoordinates, dif_pos keep]
        simp only [Sum.elim_inl, affineJet]
        refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hd.le hd1)).trans ?_
        split
        · exact hx
        · split <;> simp [hH,h0]
      | inr t =>
        have hh := mixedCoordinates_gauss e h C D 0 Z σ hd.le hd1 hH (by simp) hb (.inr t) j
        rw [mixedCoordinates, dif_pos keep] at hh ⊢
        exact hh
    · rw [mixedCoordinates, dif_neg keep]
      simpa using h0
  have hp := discLetterGauss σ ultra q _ hd.le hH hc hq k
  refine (le_div_iff₀ (pow_pos hd _)).mpr ?_
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le hd1 hk)
    (v.val.nonneg _)).trans (hp.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hH hdeg) ((v.val.nonneg _).trans (hq 0))))

include hl in
theorem trueVectorFinite (ok : FinitePlace F → Bool → FullGrid (Fin n) N → Prop)
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (J d : ℕ) (δ H M : FinitePlace F → ℝ)
    (hd : ∀ v, 0 < δ v) (hd1 : ∀ v, δ v ≤ 1) (hH : ∀ v, 1 ≤ H v)
    (hN : ∀ v : FinitePlace F, (v (N : F))⁻¹ ≤ H v)
    (hq : ∀ (v : FinitePlace F) u m, v ((q u).coeff m) ≤ M v)
    (hdeg : ∀ u, (q u).totalDegree ≤ d)
    (hb : ∀ (v : FinitePlace F) b z, ok v b z →
      ∀ (keep : chartKeep C (if b then 0 else Q.1) pureLabel z) j t (m : Fin n → ℕ),
      v (sectionJet C D (gridBlock (if b then 0 else Q.1) pureLabel z j) (keep j)
        (C.coord t) m) * δ v^(∑ i, m i) ≤ H v) :
    ∀ (v : FinitePlace F) u (y : Y), y ∉ markedBad (ok v) → ∀ k, (∑ i, k i) ≤ J →
      v (letterCoeff (q u) (mixedCoordinates e h C D ((y.1.val : F) / N)
        (fun j => (gridBlock Q label y (j.map e)).1)) k) ≤ M v * H v^d / δ v^J := by
  intro v u y hy k hk
  refine trueVectorGauss e h C D v _ _ (hd v) (hd1 v) (hH v) ?_ ?_ _ (hq v u) (hdeg u) k hk
  · rw [map_div₀,div_eq_mul_inv]
    have hn : v (y.1.val : F) ≤ 1 :=
      (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one
        (by simp) (map_one v)
    exact (mul_le_of_le_one_left (inv_nonneg.mpr (v.val.nonneg _)) hn).trans (hN v)
  intro keep j t m
  let R := fun w : E.ambientPoints F => ∀ hw : w.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
    v (sectionJet C D w hw (C.coord t) m) * δ v^(∑ i, m i) ≤ H v
  refine trueVectorProject e C Q label pureLabel hl y R ?_ keep j (keep j)
  intro a hkeep r _
  have ha : ok v a.isSome (mixedHeightProj a y) := by
    by_contra hnot
    exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,hnot⟩)
  exact hb v _ _ ha hkeep r t m

#print axioms trueVectorFinite
end Q484.Mixed
