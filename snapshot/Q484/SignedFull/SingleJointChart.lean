import Q484.SignedFull.SingleChartBound
import Q484.SignedFull.SinglePair
import Q484.HeightGrid.Coefficients

namespace Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {k d N : ℕ} [NeZero N] {β G K Vars I J : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J₁ J₀ : ℕ)
    (left : (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (w : (Fin k → Fin d) → MvPolynomial (MarkParam I J) K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
    (row col : J → I) (scale : ℕ) (idx : Vars → Option (MarkIndex I J))

def singleJointChart :=
  modelReplacement P full m J₁ J₀
    (fun r u => (left r u).map (chartSubstitution row col scale idx)) w χ ζ q

theorem singleJointChart_eval {L : ℕ} (i : MarkParam I J → Fin L)
    (l : SingleAlphabet (Fin k × β) d m) :
    (singleJointChart P full m J₁ J₀ left w χ ζ q row col scale idx l).map
        (eval (fun j => gridNode K (i j))) =
      singleLetters (RetainedBox full m J₁) (Subtype P)
        (fun r u => (left r u).map (eval (fun j => (signedSite row col scale idx i j : K))))
        (jetRight χ q full J₁ J₀
          (movingDirection β (fun v => eval (fun j => gridNode K (i j)) (w v))) ζ P m) l := by
  unfold singleJointChart
  rw [modelReplacement_eval]
  have h (r u) :
      ((left r u).map (chartSubstitution row col scale idx)).map
        (eval (fun j => gridNode K (i j))) =
      (left r u).map (eval (fun j => (signedSite row col scale idx i j : K))) := by
    ext a b : 1
    simp only [Matrix.map_apply, signedSite_eval]
  simp only [h]

theorem singleJointChart_bound (τ : K →+* ℂ) {L : ℕ} (i : MarkParam I J → Fin L)
    {B : ℝ} (hB : 0 ≤ B)
    (hleft : ∀ r u a b, ‖τ (eval (fun j => gridNode K (i j))
      (chartSubstitution row col scale idx (left r u a b)))‖ ≤ B)
    (hright : ∀ t a b, ‖τ (jetRight χ q full J₁ J₀
      (movingDirection β (fun v => eval (fun j => gridNode K (i j)) (w v))) ζ P m t a b)‖ ≤ B)
    (l : SingleAlphabet (Fin k × β) d m)
    (a b : Subtype P × ((RetainedBox full m J₁ × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))) :
    ‖τ (eval (fun j => gridNode K (i j))
      (singleJointChart P full m J₁ J₀ left w χ ζ q row col scale idx l a b))‖ ≤ B := by
  have h := congrFun (congrFun
    (singleJointChart_eval P full m J₁ J₀ left w χ ζ q row col scale idx i l) a) b
  simp only [Matrix.map_apply] at h
  rw [h]
  simp only [signedSite_eval] at hleft
  cases l with
  | inl p =>
    simp only [singleLetters, Sum.elim_inl, fieldOriginalShift, Matrix.of_apply, Matrix.map_apply]
    split_ifs
    · exact hleft _ _ _ _
    all_goals simpa using hB
  | inr t => exact hright t a b

#print axioms singleJointChart_eval
#print axioms singleJointChart_bound

open Q484.Tensor

theorem singleJointChart_pair
    (left₀ : (Fin k × β) → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (h₀ : (Fin k → Fin d) → K)
    {F : Type} [NormedField F] (embed : K →+* F) (point : MarkParam I J → F)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hleft : ∀ r u i j, localPair B ε (embed (left₀ r u i j))
      (eval point (MvPolynomial.map embed (chartSubstitution row col scale idx (left r u i j)))))
    (hw : ∀ i, eval point (MvPolynomial.map embed (w i)) = embed (h₀ i))
    (hright : ∀ t a b, ‖embed (jetRight χ q full J₁ J₀ (movingDirection β h₀) ζ P m t a b)‖ ≤ B)
    (l : SingleAlphabet (Fin k × β) d m)
    (a b : Subtype P × ((RetainedBox full m J₁ × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))) :
    localPair B ε (embed (singleLetters (RetainedBox full m J₁) (Subtype P) left₀
      (jetRight χ q full J₁ J₀ (movingDirection β h₀) ζ P m) l a b))
      (eval point (MvPolynomial.map embed
        (singleJointChart P full m J₁ J₀ left w χ ζ q row col scale idx l a b))) :=
  singlePair P full m J₁ J₀ (fun r u => (left r u).map (chartSubstitution row col scale idx))
    w χ ζ q left₀ h₀ embed point hB hε hleft hw hright l a b

#print axioms singleJointChart_pair
end
end Q484.CompareFull
