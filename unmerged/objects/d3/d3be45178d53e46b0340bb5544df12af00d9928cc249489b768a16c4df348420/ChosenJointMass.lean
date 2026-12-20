import Q484.HeightFull.ChosenGridMass
import Q484.HeightFull.ChosenJointDegree
import Q484.HeightFull.ChosenArchMass
import Q484.HeightGrid.ArchFactors
import Q484.SignedFull.SingleJetBound
namespace Q484.CompareFull
open Q484.Tensor Q484.Readout
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {r d N : ℕ} [NeZero N] {β G K Vars I J : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin (2*r)) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β))) (m J₁ J₀ : ℕ)
    (left : (Fin (2*r) × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (χ : (Fin (2*r) × β) → G → G →* Kˣ) (ζ : K) (q : (Fin (2*r) × β) → G → Fin d → ZMod N)
    (row col : J → I) (scale : ℕ) (idx : Vars → Option (MarkIndex I J))


theorem chosenJointMass [Fintype I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    {L : ℕ} (hleft : ∀ s u i j, (chartSubstitution row col scale idx (left s u i j)).totalDegree ≤ L)
    (hχ : ∀ s, Function.Injective (χ s)) (hζ : ζ ^ N = 1)
    (σ : K →ₐ[ℚ] ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hmass : ∀ s u i, ∑ j, nodeMass σ 1 (chartSubstitution row col scale idx (left s u i j)) ≤ B)
    (l : SingleAlphabet (Fin (2*r) × β) d m)
    (i : Subtype P × ((RetainedBox full m J₁ × (Fin (2*r) × β → G)) × (Fin (2*r) × β → JetIndex d J₀))) :
    let D := max L ((J₁ + full.card*(m-1))*fixedDegree row col r f a)
    let C₀ := globalMass Finset.univ (fun w : Word I J r =>
      nodeMass (Algebra.ofId ℚ ℂ) 1 (coefficients row col r f a ℚ w))
    let b := max 1 (C₀ * ((D+1:ℕ):ℝ)^fixedDegree row col r f a)
    let right := (1 + Fintype.card ↥(allSelections (Fin (2*r)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β)) : ℝ) *
          b * (1 + J₀ : ℝ)^Fintype.card (Fin (2*r) × β)) ^ (J₁ + full.card * (m-1))
    let Y := Subtype P × ((RetainedBox full m J₁ × (Fin (2*r) × β → G)) × (Fin (2*r) × β → JetIndex d J₀))
    ∑ j, nodeMass σ 1 (singleJointChart P full m J₁ J₀ left
      (fun v => coefficients row col r f a K (e ∘ v)) χ ζ q row col scale idx l i j) ≤
      Fintype.card Y * (gridMassFactor (MarkParam I J) D * max (B * ((D+1:ℕ):ℝ)^L) right) := by
  intro D C₀ b right Y
  let w := fun v => coefficients row col r f a K (e ∘ v)
  have hb : 1 ≤ b := le_max_left _ _
  have hnode (x : MarkParam I J → Fin (D+1)) (ψ : K →+* ℂ) (v : Fin (2*r) → Fin d) :
      ‖ψ (eval (fun j => gridNode K (x j)) (w v))‖ ≤ b := by
    refine (nodeMass_bound ψ.toRatAlgHom (D+1) (w v) x).trans
      ((nodeMass_scale _ _ (Nat.succ_pos D) _ (fixedMassDegree row col r f a K (e ∘ v))).trans
        (le_trans ?_ (le_max_right _ _)))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h := globalMass_le_max (fun w : Word I J r =>
      nodeMass (Algebra.ofId ℚ ℂ) 1 (coefficients row col r f a ℚ w)) (Finset.mem_univ (e ∘ v))
    simpa only [w, C₀, coefficients, nodeMass_base] using h
  have hb₀ : 0 ≤ B * ((D+1:ℕ):ℝ)^L := by positivity
  have hentry (j : Y) : nodeMass σ 1
      (singleJointChart P full m J₁ J₀ left w χ ζ q row col scale idx l i j) ≤
      gridMassFactor (MarkParam I J) D * max (B * ((D+1:ℕ):ℝ)^L) right := by
    refine gridMass_bound σ _ (chosenJointDegree P full m J₁ J₀ left χ ζ q row col scale idx e f a hleft l i j)
      (le_max_of_le_left hb₀) ?_
    intro x
    refine singleJointChart_bound P full m J₁ J₀ left w χ ζ q row col scale idx σ.toRingHom x
      (le_max_of_le_left hb₀) ?_ ?_ l i j
    · intro s u a' b'
      refine le_max_of_le_left ((nodeMass_bound σ _ _ x).trans
        ((nodeMass_scale σ _ (Nat.succ_pos D) _ (hleft s u a' b')).trans ?_))
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (Finset.single_le_sum (f:=fun j => nodeMass σ 1 (chartSubstitution row col scale idx
        (left s u a' j))) (fun _ _ => nodeMass_pos₀ _ _ _) (Finset.mem_univ b')).trans (hmass s u a')
    · intro t a' b'
      exact le_max_of_le_right (singleJetBound χ q full J₁ J₀
        (fun v => eval (fun j => gridNode K (x j)) (w v)) ζ P m hχ hζ hb (hnode x) t σ.toRingHom a' b')
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hentry j)).trans
    (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])

#print axioms chosenJointMass
end
end Q484.CompareFull
