import Q484.Unnumbered.AppBOriginalJoinN6
import Q484.Unnumbered.RealSpectrumN6
namespace Q484.Unnumbered
open Real Filter Topology Asymptotics Q484.Spectral Q484.Perimeter
open scoped Classical

theorem appBRealJoinN6 (Q : OrdinarySystem Bool) {ι : Type} {l : Filter ι} (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ : ℝ} (hd : 0 < δ)
    (U : ι → Type*) (encode : ∀ i, U i → Fin (h i ^ 2) → Bool) (Z W : ∀ i, U i → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (first : ∀ᶠ i in l, ∀ u : U i, ∃ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      Z i u - W i u = C + G + L ∧
      (∀ x y, ∃ b ≤ B i, ∃ a : ℤ, (2:ℝ)^b * C x y = a) ∧
      (∀ x y, ∃ a : ℤ, G x y = (2:ℝ)^(100*E i) * a) ∧
      (∀ x y, |L x y| ≤ 1/(2:ℝ)^(100*E i)) ∧
      (C ≠ 0 → ∃ q : RealSpectrumN6, 2 * (log (q.value C) / log 2) ≤ 2 * (E i : ℝ) - δ * E i / 2))
    (F : ∀ i, U i → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (second : ∀ᶠ i in l, ∀ u : U i, ∀ x y, ∃ a : ℤ,
      |F i u x y - W i u x y - (2:ℝ)^(20*E i) * a| ≤ 1/(2:ℝ)^(19*E i))
    (self : ∃ᶠ i in l, ∃ u : U i, 
      ∃ P : ControllerPlan (h i ^ 2) (2^(E i)),
        Z i u = ∑ s, P.output (encode i u) s ∧
        F i u = ∑ v, ∑ q, P.term v q) : False := by
  refine appBOriginalJoinN6 h E B hh r hr he k K hb hd U encode Z W ?_ F second self
  apply first.mono
  intro i hi u
  obtain ⟨C,G,L,eq,hC,hG,hL,save⟩ := hi u
  refine ⟨C,G,L,eq,hC,hG,hL,Q,fun hn => ?_⟩
  obtain ⟨q,hq⟩ := save hn
  rw [← q.agree Q C]
  exact hq

/-- The original line-to-plane induction does not presuppose a complex plane. -/
theorem appBRealDirectN6 {ι : Type} {l : Filter ι} (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ : ℝ} (hd : 0 < δ)
    (U : ι → Type*) (encode : ∀ i, U i → Fin (h i ^ 2) → Bool) (Z W : ∀ i, U i → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (first : ∀ᶠ i in l, ∀ u : U i, ∃ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      Z i u - W i u = C + G + L ∧
      (∀ x y, ∃ b ≤ B i, ∃ a : ℤ, (2:ℝ)^b * C x y = a) ∧
      (∀ x y, ∃ a : ℤ, G x y = (2:ℝ)^(100*E i) * a) ∧
      (∀ x y, |L x y| ≤ 1/(2:ℝ)^(100*E i)) ∧
      (C ≠ 0 → ∃ q : RealSpectrumN6, 2 * (log (q.value C) / log 2) ≤ 2 * (E i : ℝ) - δ * E i / 2))
    (F : ∀ i, U i → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (second : ∀ᶠ i in l, ∀ u : U i, ∀ x y, ∃ a : ℤ,
      |F i u x y - W i u x y - (2:ℝ)^(20*E i) * a| ≤ 1/(2:ℝ)^(19*E i))
    (self : ∃ᶠ i in l, ∃ u : U i, 
      ∃ P : ControllerPlan (h i ^ 2) (2^(E i)),
        Z i u = ∑ s, P.output (encode i u) s ∧
        F i u = ∑ v, ∑ q, P.term v q) : False := by
  apply appB_rank_actual h E B hh r hr he k K hb hd
  apply (self.and_eventually (first.and second)).mono
  rintro i ⟨⟨u,P,hZ,hF⟩,hfirst,hsecond⟩
  obtain ⟨C,G,L,eq,hC,hG,hL,save⟩ := hfirst u
  refine ⟨Z i u,W i u,F i u,C,G,L,
    hZ.trans ((P.total (encode i u)).trans (congrArg (1 + ·) hF.symm)),
    eq,?_,hG,hL,hsecond u,?_⟩
  · intro x y
    obtain ⟨b,hb',a,ha⟩ := hC x y
    refine ⟨(2:ℤ)^(B i - b) * a, ?_⟩
    push_cast
    rw [← ha, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hb']
  · intro pos
    obtain ⟨q,hq⟩ := save (by intro hc; simp [hc] at pos)
    obtain ⟨A,V,W',R,hA,hW,hR⟩ := Q484.Rank.rankFactor C
    have lower := q.restrict W' C R
    rw [hW,hR,q.unit] at lower
    have upper := q.restrict A (1 : Matrix (Fin C.rank) (Fin C.rank) ℝ) V
    rw [Matrix.mul_one,hA,q.unit] at upper
    rw [← le_antisymm upper lower]
    exact hq

#print axioms appBRealJoinN6
#print axioms appBRealDirectN6
end Q484.Unnumbered
