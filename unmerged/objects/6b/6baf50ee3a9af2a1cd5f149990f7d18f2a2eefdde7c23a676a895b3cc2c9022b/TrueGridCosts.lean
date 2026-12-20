import Q484.MixedFull.TrueRowCosts
import Q484.MixedFull.RootRowEnvelope
import Q484.MixedFull.TrueTorusJoint

namespace Q484.Mixed
open Q484.Local Q484.Smooth NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

variable {F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

theorem trueGridCosts {T : Type} [Fintype T] {N : ℕ} (J : ℕ)
    (a : S → I → (Fin d → ℕ) → F) (x : T → Fˣ) (row : I → ℕ) (y : I → T → Fˣ)
    (χ : S → T → ℤ) (weights : S → Fin d → ℤ)
    (hN : 0 < N) (hrow : ∀ i, row i ≤ N) (hy : ∀ i t, (y i t : F)^N = (x t : F)^row i)
    {U V H₀ : ℝ} (hU : 0 ≤ U) (hχ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ U)
    (hw : ∀ u i, |(weights u i : ℝ)| ≤ V)
    (f₀ : FinitePlace F → ℝ) (a₀ : InfinitePlace F → ℝ)
    (hf₀ : ∀ l, 0 ≤ f₀ l) (ha₀ : ∀ l, 0 ≤ a₀ l) (hcost : ∀ v, coefficientCost v f₀ a₀ ≤ H₀)
    (hfin : ∀ (l : FinitePlace F) t, l (x t : F) ≤ Real.exp (f₀ l) ∧ l ((x t : F)⁻¹) ≤ Real.exp (f₀ l))
    (harch : ∀ (l : InfinitePlace F) t, ‖l.embedding (x t : F)‖ ≤ Real.exp (a₀ l) ∧
      ‖l.embedding ((x t : F)⁻¹)‖ ≤ Real.exp (a₀ l))
    (R : ℝ) (c : ℕ) (cost recv arch : ℝ)
    (sample : Finset I) (p B : ℕ) (bad : FinitePlace F → Finset I)
    (bad' : InfinitePlace F → Finset I) (H₁ : ℝ) (b : FinitePlace F → ℝ)
    (aa : InfinitePlace F → ℝ) (A Hbudget recvHeight aMax : ℝ)
    (f : FinitePlace F → ℝ) (r : InfinitePlace F → ℝ)
    (ha : ∀ y, jointEnvelope (K := F) (fun z => ∃ u j, (∑ i, j i) ≤ J ∧ a u y j = z) H₁)
    (hf : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J → l (a u i k) ≤ f l)
    (hr : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J → ‖l.embedding (a u i k)‖ ≤ r l)
    (budget :
      let g := fun l : FinitePlace F => Real.exp (U*f₀ l) * (l (J.factorial : F))⁻¹
      let s := fun l : InfinitePlace F => Real.exp (U*a₀ l) * (max 1 V)^J
      let H₂ := U*H₀ + Real.log (J.factorial : ℝ) + J * Real.log (max 1 V)
      (∀ l, f l * g l ≤ (2:ℝ)^b l) ∧
      (∀ l, (Fintype.card (JetIndex d (J+1)) : ℝ) * (r l * s l) ≤ (2:ℝ)^aa l) ∧
      let H := H₁ + H₂ + Real.log ((Fintype.card (JetIndex d (J+1)) : ℝ) + 1)
    sample.Nonempty ∧ p^2 ≤ sample.card ∧ R^31 ≤ (p:ℝ) ∧
    (∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c) ∧
    (∀ l x, (sample.filter fun y => x+y ∈ bad' l).card ≤ c) ∧
    0 ≤ H ∧ ballThreshold F + sample.card * H ≤ B * Real.log 2 ∧
    0 ≤ A ∧ 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A ∧
    (∀ w, 0 ≤ b w) ∧ (∀ w, 0 ≤ aa w) ∧
    (∀ s, coefficientCost s b aa ≤ Hbudget) ∧
    (∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v))) ∧
    (∀ v, aa v ≤ aMax) ∧
    (B + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2 ≤ cost ∧
    max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (sample.card.factorial : ℝ)^c) ≤ (2:ℝ)^recv ∧
    (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^arch) :
    jetRowCosts q place J (fun u i₀ j (_ : Unit) => jetConvolution (a u i₀) (torusJet (y i₀) (χ u) (fun i => (weights u i : F))) j)
      R c cost recv arch := by
  have fin : ∀ (l : FinitePlace F) z, (∃ i j, (y i j : F) = z ∨ (y i j : F)⁻¹ = z) →
      l z ≤ Real.exp (f₀ l) := by
    rintro l _ ⟨i,j,h|h⟩ <;> subst_vars
    · exact rootRow_le l (fun z => apply_nonneg l z) (map_pow l) hN (hrow i) (hy i j)
        (hf₀ l) (hfin l j).1
    · exact rootRow_le l (fun z => apply_nonneg l z) (map_pow l) hN (hrow i)
        (by rw [inv_pow,hy,inv_pow]) (hf₀ l) (hfin l j).2
  have arch₀ : ∀ (l : InfinitePlace F) z, (∃ i j, (y i j : F) = z ∨ (y i j : F)⁻¹ = z) →
      ‖l.embedding z‖ ≤ Real.exp (a₀ l) := by
    rintro l _ ⟨i,j,h|h⟩ <;> subst_vars
    · exact rootRow_le (fun z => ‖l.embedding z‖) (fun _ => norm_nonneg _)
        (by intros; simp [map_pow,norm_pow]) hN (hrow i) (hy i j) (ha₀ l) (harch l j).1
    · exact rootRow_le (fun z => ‖l.embedding z‖) (fun _ => norm_nonneg _)
        (by intros; simp [map_pow,norm_pow]) hN (hrow i)
        (by rw [inv_pow,hy,inv_pow]) (ha₀ l) (harch l j).2
  obtain ⟨hfg,hrs,rest⟩ := budget
  refine trueRowCosts q place J a (fun u i => torusJet (y i) (χ u) (fun j => (weights u j : F)))
    R c cost recv arch sample p B bad bad' H₁
    (U*H₀ + Real.log (J.factorial : ℝ) + J * Real.log (max 1 V))
    b aa A Hbudget recvHeight aMax f (fun l => Real.exp (U*f₀ l) * (l (J.factorial : F))⁻¹)
    r (fun l => Real.exp (U*a₀ l) * (max 1 V)^J) ha ?_ hf ?_ hr ?_ hfg hrs rest
  · intro i
    apply trueTorusJoint J (y i) χ weights hU hχ hw
    exact ⟨f₀,a₀,hf₀,ha₀,fun l z hz => fin l z ⟨i,hz⟩,
      fun l z hz => arch₀ l z ⟨i,hz⟩,hcost⟩
  · intro l u i _ k hk
    exact trueTorusFinite l (y i) (χ u) (weights u) (hχ u) (hf₀ l)
      (fun j => fin l _ ⟨i,j,Or.inl rfl⟩) (fun j => fin l _ ⟨i,j,Or.inr rfl⟩) k hk
  · intro l u i _ k hk
    exact trueTorusArch l.embedding (y i) (χ u) (weights u) (hχ u) (ha₀ l)
      (fun j => arch₀ l _ ⟨i,j,Or.inl rfl⟩) (fun j => arch₀ l _ ⟨i,j,Or.inr rfl⟩) (hw u) k hk

#print axioms trueGridCosts
end Q484.Mixed

