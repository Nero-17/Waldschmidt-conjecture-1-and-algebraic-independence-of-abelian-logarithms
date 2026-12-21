import Q484.HeightFull.ChosenJointReceive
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


local notation "Rows" => Subtype P × ((RetainedBox full m J₁ × (Fin (2*r) × β → G)) × (Fin (2*r) × β → JetIndex d J₀))
theorem chosenStreamReceive [Finite I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (raw : BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (Z : SingleAlphabet (Fin (2*r) × β) d m → Matrix Rows Rows K)
    (hZ : ∀ l, Z l = singleLetters (RetainedBox full m J₁) (Subtype P) (fun _ u => raw u * corr)
      (jetRight χ q full J₁ J₀ (movingDirection β
        (fun v => pureCoordinates (2*r) (direction I J K) (e ∘ v))) ζ P m) l)
    {F : Type} [NormedField F] [CharZero F] [IsUltrametricDist F]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (σ : K →+* F) {E : Type} [Field E] [CharZero E] (incl : E →+* F) (z : MarkParam I J → E)
    (hf : aeval (projectMarks z) f = 0)
    {small M prec : ℝ}
    (hleft : ∀ s u i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*prec)) (σ ((raw u * corr) i j))
      (eval (incl ∘ z) (MvPolynomial.map σ (chartSubstitution row col scale idx (left s u i j)))))
    (hχ : ∀ s, Function.Injective (χ s)) (hroot : ζ ^ N = 1)
    (hden : Real.log ((Fintype.card (Fin (2*r) × β → G) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ≤ small * Real.log 2)
    (hM : small ≤ M)
    (l : SingleAlphabet (Fin (2*r) × β) d m)
    (i j : Subtype P × ((RetainedBox full m J₁ × (Fin (2*r) × β → G)) × (Fin (2*r) × β → JetIndex d J₀))) :
    localPair ((2:ℝ)^M) ((2:ℝ)^(-40*prec)) (σ (Z l i j))
      (eval (incl ∘ z) (MvPolynomial.map σ (singleJointChart P full m J₁ J₀ left
        (fun v => coefficients row col r f a K (e ∘ v)) χ ζ q row col scale idx l i j))) :=
  by
  rw [hZ]
  have hb : ((Fintype.card (Fin (2*r) × β → G) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ≤ (2:ℝ)^M := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow (by norm_num : (0:ℝ) < 2)]
    exact hden.trans (mul_le_mul_of_nonneg_right hM (Real.log_nonneg (by norm_num)))
  exact chosenJointReceive P full m J₁ J₀ left χ ζ q row col scale idx e f a
    (fun _ u => raw u * corr) p σ incl z hf (by positivity) (by positivity) hleft hχ hroot hb l i j

#print axioms chosenStreamReceive
end
end Q484.CompareFull

