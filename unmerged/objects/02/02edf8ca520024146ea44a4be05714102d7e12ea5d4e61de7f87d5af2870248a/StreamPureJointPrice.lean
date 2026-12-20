import Q484.SingleCrystal.DyadicStreamManyDirection
import Q484.HeightFull.ChosenJointMass
import Q484.HeightFull.ChosenModelIdeal
namespace Q484.CompareFull
open Q484.Tensor Q484.Readout
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {r d N : ℕ} [NeZero N] {β G K I J : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin (r)) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin (r)) (β × Fin d))ᶜ) ⊕ (Fin (r) → β))) (m J₁ J₀ : ℕ)
    (left : (Fin (r) × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial (MarkParam I J) K))
    (χ : (Fin (r) × β) → G → G →* Kˣ) (ζ : K) (q : (Fin (r) × β) → G → Fin d → ZMod N)



theorem streamPureZeroOne {ι K : Type} [Field K] {r d : ℕ} (e : Fin d ≃ Q484.CrystalFull.Letter ι)
    (v : Fin r → Fin d) :
    pureCoordinates r (Q484.JointCrystal.manyDirection ι K ∘ e) v = 0 ∨
    pureCoordinates r (Q484.JointCrystal.manyDirection ι K ∘ e) v = 1 := by
  let f := Q484.JointCrystal.manyDirection ι K ∘ e
  have hd (j : Fin d) : f j = 0 ∨ f j = 1 := by
    simp only [f,Function.comp_apply,Q484.JointCrystal.manyDirection,Matrix.one_apply]
    split <;> simp
  by_cases h : ∃ i, f (v i) = 0
  · obtain ⟨i,hi⟩ := h
    exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  · exact .inr (Finset.prod_eq_one fun i _ => (hd _).resolve_left fun hi => h ⟨i,hi⟩)

theorem manyPureJointDegree [Finite I] [Fintype J] [DecidableEq J]

    {ι : Type} (e : Fin d ≃ Q484.CrystalFull.Letter ι)
    {L : ℕ} (hleft : ∀ s u i j, (left s u i j).totalDegree ≤ L)
    (l : SingleAlphabet (Fin (r) × β) d m)
    (i j : Subtype P × ((RetainedBox full m J₁ × (Fin (r) × β → G)) × (Fin (r) × β → JetIndex d J₀))) :
    (modelReplacement P full m J₁ J₀ left
      (fun v => MvPolynomial.C (pureCoordinates (r) (Q484.JointCrystal.manyDirection ι K ∘ e) v)) χ ζ q l i j).totalDegree ≤
      max L ((J₁ + full.card*(m-1))*(0:ℕ)) := by
  refine modelReplacement_degree_max P full m J₁ J₀
    left
    (fun v => MvPolynomial.C (pureCoordinates (r) (Q484.JointCrystal.manyDirection ι K ∘ e) v)) χ ζ q hleft ?_ l i j
  intro v
  simp

private theorem manyPure_bound (w : (Fin (r) → Fin d) → MvPolynomial (MarkParam I J) K) (τ : K →+* ℂ) {L : ℕ} (i : MarkParam I J → Fin L)
    {B : ℝ} (hB : 0 ≤ B)
    (hleft : ∀ r u a b, ‖τ (eval (fun j => gridNode K (i j))
      (left r u a b))‖ ≤ B)
    (hright : ∀ t a b, ‖τ (jetRight χ q full J₁ J₀
      (movingDirection β (fun v => eval (fun j => gridNode K (i j)) (w v))) ζ P m t a b)‖ ≤ B)
    (l : SingleAlphabet (Fin (r) × β) d m)
    (a b : Subtype P × ((RetainedBox full m J₁ × (Fin (r) × β → G)) × (Fin (r) × β → JetIndex d J₀))) :
    ‖τ (eval (fun j => gridNode K (i j))
      (modelReplacement P full m J₁ J₀ left w χ ζ q l a b))‖ ≤ B := by
  have h := congrFun (congrFun
    (modelReplacement_eval P full m J₁ J₀ left w χ ζ q (fun j => gridNode K (i j)) l) a) b
  simp only [Matrix.map_apply] at h
  rw [h]

  cases l with
  | inl p =>
    simp only [singleLetters, Sum.elim_inl, fieldOriginalShift, Matrix.of_apply, Matrix.map_apply]
    split_ifs
    · exact hleft _ _ _ _
    all_goals simpa using hB
  | inr t => exact hright t a b



open scoped NumberField
theorem manyPureJointMass [Fintype I] [Fintype J] [DecidableEq J]

    {ι : Type} (e : Fin d ≃ Q484.CrystalFull.Letter ι)
    {L : ℕ} (hleft : ∀ s u i j, (left s u i j).totalDegree ≤ L)
    (hχ : ∀ s, Function.Injective (χ s)) (hζ : ζ ^ N = 1)
    (σ : K →ₐ[ℚ] ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hmass : ∀ s u i, ∑ j, nodeMass σ 1 (left s u i j) ≤ B)
    (l : SingleAlphabet (Fin (r) × β) d m)
    (i : Subtype P × ((RetainedBox full m J₁ × (Fin (r) × β → G)) × (Fin (r) × β → JetIndex d J₀))) :
    let D := max L ((J₁ + full.card*(m-1))*(0:ℕ))
    let b : ℝ := 1
    let right := (1 + Fintype.card ↥(allSelections (Fin (r)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (r)) (β × Fin d))ᶜ) ⊕ (Fin (r) → β)) : ℝ) *
          b * (1 + J₀ : ℝ)^Fintype.card (Fin (r) × β)) ^ (J₁ + full.card * (m-1))
    let Y := Subtype P × ((RetainedBox full m J₁ × (Fin (r) × β → G)) × (Fin (r) × β → JetIndex d J₀))
    ∑ j, nodeMass σ 1 (modelReplacement P full m J₁ J₀ left
      (fun v => MvPolynomial.C (pureCoordinates (r) (Q484.JointCrystal.manyDirection ι K ∘ e) v)) χ ζ q l i j) ≤
      Fintype.card Y * (gridMassFactor (MarkParam I J) D * max (B * ((D+1:ℕ):ℝ)^L) right) := by
  intro D b right Y
  let w : (Fin r → Fin d) → MvPolynomial (MarkParam I J) K := fun v => MvPolynomial.C (pureCoordinates (r) (Q484.JointCrystal.manyDirection ι K ∘ e) v)
  have hb : 1 ≤ b := le_rfl
  have hnode (x : MarkParam I J → Fin (D+1)) (ψ : K →+* ℂ) (v : Fin (r) → Fin d) :
      ‖ψ (eval (fun j => gridNode K (x j)) (w v))‖ ≤ b := by
    rcases streamPureZeroOne (K:=K) e v with h|h <;> simp [w,h,b]
  have hb₀ : 0 ≤ B * ((D+1:ℕ):ℝ)^L := by positivity
  have hentry (j : Y) : nodeMass σ 1
      (modelReplacement P full m J₁ J₀ left w χ ζ q l i j) ≤
      gridMassFactor (MarkParam I J) D * max (B * ((D+1:ℕ):ℝ)^L) right := by
    refine gridMass_bound σ _ (manyPureJointDegree P full m J₁ J₀ left χ ζ q e hleft l i j)
      (le_max_of_le_left hb₀) ?_
    intro x
    refine manyPure_bound P full m J₁ J₀ left χ ζ q w σ.toRingHom x
      (le_max_of_le_left hb₀) ?_ ?_ l i j
    · intro s u a' b'
      refine le_max_of_le_left ((nodeMass_bound σ _ _ x).trans
        ((nodeMass_scale σ _ (Nat.succ_pos D) _ (hleft s u a' b')).trans ?_))
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (Finset.single_le_sum (f:=fun j => nodeMass σ 1 (left s u a' j)) (fun _ _ => nodeMass_pos₀ _ _ _) (Finset.mem_univ b')).trans (hmass s u a')
    · intro t a' b'
      exact le_max_of_le_right (singleJetBound χ q full J₁ J₀
        (fun v => eval (fun j => gridNode K (x j)) (w v)) ζ P m hχ hζ hb (hnode x) t σ.toRingHom a' b')
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hentry j)).trans
    (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])


open scoped NumberField
theorem manyPureJointBudget [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

    {ι : Type} (e : Fin d ≃ Q484.CrystalFull.Letter ι)
    {L : ℕ} {E : Ideal (𝓞 K)} {cost small : ℝ}
    (hleft : ∀ s u i j, (left s u i j).totalDegree ≤ L)
    (he : E ≠ ⊥) (hcost : normalizedLogNorm E ≤ cost)
    (hl : ∀ s u i j, gridIdealClear E (left s u i j))
    (hroot : ζ ^ N = 1)
    (hden : Real.log ((Fintype.card (Fin (r) × β → G) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ≤ small * Real.log 2) :
    let T := J₁ + full.card * (m-1)
    let n := Fintype.card (Fin (r) × β → G) * ((1:ℕ))^T * T.factorial
    let den := E * Ideal.span {(n : 𝓞 K)}
    let letters := modelReplacement P full m J₁ J₀ left
      (fun v => MvPolynomial.C (pureCoordinates (r) (Q484.JointCrystal.manyDirection ι K ∘ e) v)) χ ζ q
    den ≠ ⊥ ∧
    normalizedLogNorm den ≤ cost + (small * Real.log 2 + T * Real.log ((1:ℕ) : ℝ)) ∧
    (∀ l i j, (letters l i j).totalDegree ≤ max L (T * (0:ℕ))) ∧
    ∀ l i j, gridIdealClear den (letters l i j) := by
  intro T n den letters
  have hc : 0 < (1:ℕ) := by decide
  obtain ⟨hn,hlog,hclear⟩ := chosenModelIdeal P full m J₁ J₀
    left
    (fun v => MvPolynomial.C (pureCoordinates (r) (Q484.JointCrystal.manyDirection ι K ∘ e) v)) χ ζ q hc he hl
    (by
      intro v
      rcases streamPureZeroOne (K:=K) e v with h|h
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩) hroot
  refine ⟨hn,?_,manyPureJointDegree P full m J₁ J₀ left χ ζ q e hleft,hclear⟩
  change normalizedLogNorm den = normalizedLogNorm E + Real.log (n:ℝ) at hlog
  rw [hlog]
  apply add_le_add hcost
  unfold n
  rw [mul_right_comm,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),Nat.cast_pow,Real.log_pow]
  exact add_le_add hden le_rfl


open scoped NumberField
theorem manyPureJointPrice [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

    {ι : Type} (e : Fin d ≃ Q484.CrystalFull.Letter ι)
    {L : ℕ} {E : Ideal (𝓞 K)} {cost small : ℝ}
    (hleft : ∀ s u i j, (left s u i j).totalDegree ≤ L)
    (he : E ≠ ⊥) (hcost : normalizedLogNorm E ≤ cost)
    (hl : ∀ s u i j, gridIdealClear E (left s u i j))
    (hroot : ζ ^ N = 1)
    (hden : Real.log ((Fintype.card (Fin (r) × β → G) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ≤ small * Real.log 2) 
    (hχ : ∀ s, Function.Injective (χ s)) {B : ℝ} (hB : 0 ≤ B)
    (hmass : ∀ (σ : K →ₐ[ℚ] ℂ) s u i,
      ∑ j, nodeMass σ 1 (left s u i j) ≤ B) :
    let T := J₁ + full.card * (m-1)
    let n := Fintype.card (Fin (r) × β → G) * ((1:ℕ))^T * T.factorial
    let den := E * Ideal.span {(n : 𝓞 K)}
    let letters := modelReplacement P full m J₁ J₀ left
      (fun v => MvPolynomial.C (pureCoordinates (r) (Q484.JointCrystal.manyDirection ι K ∘ e) v)) χ ζ q
    let D := max L ((J₁ + full.card*(m-1))*(0:ℕ))
    let b : ℝ := 1
    let right := (1 + Fintype.card ↥(allSelections (Fin (r)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (r)) (β × Fin d))ᶜ) ⊕ (Fin (r) → β)) : ℝ) *
          b * (1 + J₀ : ℝ)^Fintype.card (Fin (r) × β)) ^ (J₁ + full.card * (m-1))
    let Y := Subtype P × ((RetainedBox full m J₁ × (Fin (r) × β → G)) × (Fin (r) × β → JetIndex d J₀))
    den ≠ ⊥ ∧
    normalizedLogNorm den ≤ cost + (small * Real.log 2 + T * Real.log ((1:ℕ) : ℝ)) ∧
    (∀ l i j, (letters l i j).totalDegree ≤ D) ∧
    (∀ l i j, gridIdealClear den (letters l i j)) ∧
    ∀ (σ : K →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass σ 1 (letters l i j) ≤
      Fintype.card Y * (gridMassFactor (MarkParam I J) D * max (B * ((D+1:ℕ):ℝ)^L) right) := by
  obtain ⟨hne,hbudget,hdeg,hclear⟩ := manyPureJointBudget P full m J₁ J₀ left χ ζ q
    e hleft he hcost hl hroot hden
  exact ⟨hne,hbudget,hdeg,hclear,fun σ =>
    manyPureJointMass P full m J₁ J₀ left χ ζ q e hleft hχ hroot σ hB (hmass σ)⟩


#print axioms manyPureJointPrice
end
end Q484.CompareFull


