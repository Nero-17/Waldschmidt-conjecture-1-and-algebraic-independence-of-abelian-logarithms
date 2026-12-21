import Q484.Katz.Entry77FullBounds
import Q484.HeightFull.ChosenJointMass
import Q484.HeightFull.ChosenModelIdeal
namespace Q484.Katz
open Q484.CompareFull Q484.JointCrystal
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
    (P : (↥(allSelections (Fin (2*r)) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β))) (m J₁ J₀ : ℕ)
    (left : (Fin (2*r) × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial (MarkParam I J) K))
    (χ : (Fin (2*r) × β) → G → G →* Kˣ) (ζ : K) (q : (Fin (2*r) × β) → G → Fin d → ZMod N)
private theorem entry77JointBound (w : (Fin (2*r) → Fin d) → MvPolynomial (MarkParam I J) K) (τ : K →+* ℂ) {L : ℕ} (i : MarkParam I J → Fin L)
    {B : ℝ} (hB : 0 ≤ B)
    (hleft : ∀ r u a b, ‖τ (eval (fun j => gridNode K (i j))
      (left r u a b))‖ ≤ B)
    (hright : ∀ t a b, ‖τ (jetRight χ q full J₁ J₀
      (movingDirection β (fun v => eval (fun j => gridNode K (i j)) (w v))) ζ P m t a b)‖ ≤ B)
    (l : SingleAlphabet (Fin (2*r) × β) d m)
    (a b : Subtype P × ((RetainedBox full m J₁ × (Fin (2*r) × β → G)) × (Fin (2*r) × β → JetIndex d J₀))) :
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
end
open scoped NumberField
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option Elab.async false
theorem entry77ModelMassOfBounds {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
    (f : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ) {n : ℕ} (y : Node I J n)
    {E : ℕ} {C₀ : ℝ}
    (hbound : ∀ (F : Type) [Field F] [NumberField F] (τ : F →ₐ[ℚ] ℂ)
      (v : Fin (2 * degreeBound f) → Col I J),
      (MvPolynomial.map (algebraMap ℚ F) (entry77FullPoly entry77Idx f
        (fiveShears (fun i => ((y (.inr i)).val : ℚ))) v)).totalDegree ≤ E ∧
      nodeMass τ 1 (MvPolynomial.map (algebraMap ℚ F) (entry77FullPoly entry77Idx f
        (fiveShears (fun i => ((y (.inr i)).val : ℚ))) v)) ≤ C₀) :
    ∀ (K : Type) [Field K] [NumberField K],
    let r := degreeBound f
    ∀ {d N : ℕ} [NeZero N] {β G : Type} [Fintype β] [DecidableEq β]
    [Group G] [Fintype G] [DecidableEq G] (e : Fin d → Col I J)
    (P : (↥(allSelections (Fin (2*r)) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β))) (m J₁ J₀ : ℕ)
    (left : (Fin (2*r) × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial (MarkParam (Fin 2) Empty) K))
    (χ : (Fin (2*r) × β) → G → G →* Kˣ) (ζ : K) (q : (Fin (2*r) × β) → G → Fin d → ZMod N)
    {L : ℕ} (hleft : ∀ s u i j, (left s u i j).totalDegree ≤ L)
    (hχ : ∀ s, Function.Injective (χ s)) (hζ : ζ ^ N = 1)
    (σ : K →ₐ[ℚ] ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hmass : ∀ s u i, ∑ j, nodeMass σ 1 (left s u i j) ≤ B)
    (l : SingleAlphabet (Fin (2*r) × β) d m)
    (i : Subtype P × ((RetainedBox full m J₁ × (Fin (2*r) × β → G)) × (Fin (2*r) × β → JetIndex d J₀))),
    let D := max L ((J₁ + full.card*(m-1))*E)
    let w := fun v : Fin (2*r) → Fin d => MvPolynomial.map (algebraMap ℚ K) (entry77FullPoly entry77Idx f
      (fiveShears (fun i => ((y (.inr i)).val : ℚ))) (e ∘ v))
    let b := max 1 (C₀ * ((D+1:ℕ):ℝ)^E)
    let right := (1 + Fintype.card ↥(allSelections (Fin (2*r)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β)) : ℝ) *
          b * (1 + J₀ : ℝ)^Fintype.card (Fin (2*r) × β)) ^ (J₁ + full.card * (m-1))
    let Y := Subtype P × ((RetainedBox full m J₁ × (Fin (2*r) × β → G)) × (Fin (2*r) × β → JetIndex d J₀))
    ∑ j, nodeMass σ 1 (modelReplacement P full m J₁ J₀ left
      w χ ζ q l i j) ≤
      Fintype.card Y * (gridMassFactor (MarkParam (Fin 2) Empty) D * max (B * ((D+1:ℕ):ℝ)^L) right) := by
  intro K _ _ r d N _ β G _ _ _ _ _ e P _ _ full m J₁ J₀ left χ ζ q L hleft hχ hζ σ B hB hmass l i D w b right Y
  have hd (v : Fin (2*r) → Fin d) : (w v).totalDegree ≤ E := (hbound K σ (e ∘ v)).1
  have hb : 1 ≤ b := le_max_left _ _
  have hnode (x : MarkParam (Fin 2) Empty → Fin (D+1)) (ψ : K →+* ℂ) (v : Fin (2*r) → Fin d) :
      ‖ψ (eval (fun j => gridNode K (x j)) (w v))‖ ≤ b := by
    refine (nodeMass_bound ψ.toRatAlgHom (D+1) (w v) x).trans
      ((nodeMass_scale _ _ (Nat.succ_pos D) _ (hd v)).trans
        (le_trans ?_ (le_max_right _ _)))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (hbound K ψ.toRatAlgHom (e ∘ v)).2
  have hb₀ : 0 ≤ B * ((D+1:ℕ):ℝ)^L := by positivity
  have hentry (j : Y) : nodeMass σ 1
      (modelReplacement P full m J₁ J₀ left w χ ζ q l i j) ≤
      gridMassFactor (MarkParam (Fin 2) Empty) D * max (B * ((D+1:ℕ):ℝ)^L) right := by
    refine gridMass_bound σ _ (modelReplacement_degree_max P full m J₁ J₀ left w χ ζ q hleft hd l i j)
      (le_max_of_le_left hb₀) ?_
    intro x
    refine entry77JointBound P full m J₁ J₀ left χ ζ q w σ.toRingHom x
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
#print axioms entry77ModelMassOfBounds
theorem entry77ModelMass {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
    (f : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ) {n : ℕ} (y : Node I J n) :
    ∃ (E : ℕ) (C₀ : ℝ), 1 ≤ C₀ ∧
    ∀ (K : Type) [Field K] [NumberField K],
    let r := degreeBound f
    ∀ {d N : ℕ} [NeZero N] {β G : Type} [Fintype β] [DecidableEq β]
    [Group G] [Fintype G] [DecidableEq G] (e : Fin d → Col I J)
    (P : (↥(allSelections (Fin (2*r)) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β))) (m J₁ J₀ : ℕ)
    (left : (Fin (2*r) × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial (MarkParam (Fin 2) Empty) K))
    (χ : (Fin (2*r) × β) → G → G →* Kˣ) (ζ : K) (q : (Fin (2*r) × β) → G → Fin d → ZMod N)
    {L : ℕ} (hleft : ∀ s u i j, (left s u i j).totalDegree ≤ L)
    (hχ : ∀ s, Function.Injective (χ s)) (hζ : ζ ^ N = 1)
    (σ : K →ₐ[ℚ] ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hmass : ∀ s u i, ∑ j, nodeMass σ 1 (left s u i j) ≤ B)
    (l : SingleAlphabet (Fin (2*r) × β) d m)
    (i : Subtype P × ((RetainedBox full m J₁ × (Fin (2*r) × β → G)) × (Fin (2*r) × β → JetIndex d J₀))),
    let D := max L ((J₁ + full.card*(m-1))*E)
    let w := fun v : Fin (2*r) → Fin d => MvPolynomial.map (algebraMap ℚ K) (entry77FullPoly entry77Idx f
      (fiveShears (fun i => ((y (.inr i)).val : ℚ))) (e ∘ v))
    let b := max 1 (C₀ * ((D+1:ℕ):ℝ)^E)
    let right := (1 + Fintype.card ↥(allSelections (Fin (2*r)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β)) : ℝ) *
          b * (1 + J₀ : ℝ)^Fintype.card (Fin (2*r) × β)) ^ (J₁ + full.card * (m-1))
    let Y := Subtype P × ((RetainedBox full m J₁ × (Fin (2*r) × β → G)) × (Fin (2*r) × β → JetIndex d J₀))
    ∑ j, nodeMass σ 1 (modelReplacement P full m J₁ J₀ left
      w χ ζ q l i j) ≤
      Fintype.card Y * (gridMassFactor (MarkParam (Fin 2) Empty) D * max (B * ((D+1:ℕ):ℝ)^L) right) := by
  obtain ⟨E,C₀,hC,hbound⟩ := entry77FullBounds f y
  exact ⟨E,C₀,hC,entry77ModelMassOfBounds f y hbound⟩
#print axioms entry77ModelMass
end Q484.Katz
