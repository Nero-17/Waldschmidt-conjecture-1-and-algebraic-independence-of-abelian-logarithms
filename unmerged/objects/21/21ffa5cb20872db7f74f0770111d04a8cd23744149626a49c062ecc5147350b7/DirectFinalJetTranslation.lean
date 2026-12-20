import Q484.SignedFull.DirectFinalJetInterpolation
import Q484.SignedFull.DirectGridPolynomial

namespace Q484.Signed.Direct
open Q484.JointCrystal Q484.Crystal Q484.CrystalFull Q484.Criterion MvPolynomial
open Q484.HeightGrid Q484.MovingCompare Q484.Readout Q484.Tensor Q484.Smooth Q484.Spectral
open scoped Classical
noncomputable section
variable {I J S F K : Type} [Field F] [Field K] {L : ℕ}

def finalJetOffset (L : ℕ) : FinalParam I J S → ℕ :=
  Sum.elim (fun _ => 0) (fun j => if j.2.1 = j.2.2 then 2*L else 0)

def finalJetTranslate (L : ℕ) :
    MvPolynomial (FinalParam I J S) F →+* MvPolynomial (FinalParam I J S) F :=
  eval₂Hom C (fun i => X i + (finalJetOffset L i : MvPolynomial (FinalParam I J S) F))

theorem finalJetTranslate_eval (σ : F →+* K) (x : FinalParam I J S → K)
    (P : MvPolynomial (FinalParam I J S) F) :
    eval₂Hom σ x (finalJetTranslate L P) =
      eval₂Hom σ (fun i => x i + (finalJetOffset L i : K)) P := by
  have he : (eval₂Hom σ x).comp (finalJetTranslate L) =
      eval₂Hom σ (fun i => x i + (finalJetOffset L i : K)) := by
    ext <;> simp [finalJetTranslate]
  exact DFunLike.congr_fun he P

theorem finalJetTranslate_node (σ : F →+* ℂ) (a : FinalParam I J S → Fin L)
    (P : MvPolynomial (FinalParam I J S) F) :
    eval₂Hom σ (fun i => gridNode ℂ (a i)) (finalJetTranslate L P) =
      eval₂Hom σ (finalJetNode a) P := by
  rw [finalJetTranslate_eval]
  have h : (fun i => gridNode ℂ (a i) + (finalJetOffset L i : ℂ)) = finalJetNode a := by
    funext i
    cases i <;> simp [finalJetNode,finalJetOffset,gridNode,manyEntries,shiftedFrame]
  rw [h]

def finalJetPreimage (L : ℕ) (m : MarkIndex I J → K) (B : S → Matrix (Fin 2) (Fin 2) K) :
    FinalParam I J S → K := fun i => manyEntries m B i - (finalJetOffset L i : K)

theorem finalJetTranslate_target (σ : F →+* K) (m : MarkIndex I J → K)
    (B : S → Matrix (Fin 2) (Fin 2) K) (P : MvPolynomial (FinalParam I J S) F) :
    eval₂Hom σ (finalJetPreimage L m B) (finalJetTranslate L P) =
      eval₂Hom σ (manyEntries m B) P := by
  rw [finalJetTranslate_eval]
  simp [finalJetPreimage]

variable {X Y V W Z : Type} [Fintype X] [DecidableEq X]

theorem finalJetGrid_eval (places : Finset V)
    (poly : ↥places → Z → Matrix X X (MvPolynomial (MarkParam I J) F))
    (z : F) (words : W → List Z) {r : ℕ} (out : Word I J r → Matrix Y X F) (input : Matrix X Y F)
    (v : ↥places) (σ : F →+* K) (x : FinalParam I J S → K)
    (sub : MarkParam I J → MvPolynomial (FinalParam I J S) F)
    (l : W × Y) (k : Y) (b : Word I J r) :
    let φ := (eval₂Hom σ x).comp (eval₂Hom C sub)
    φ (gridPolynomial places poly z words out input v.val l k b) =
      sliceMatrix (fun t => (poly v t).map φ) words ((z • out b).map σ) (input.map σ) l k := by
  intro φ
  have he : φ = (eval (eval₂Hom σ x ∘ sub)).comp (MvPolynomial.map σ) := by
    ext <;> simp [φ]
  rw [he]
  exact gridPolynomial_eval places poly z words out input v σ _ l k b

theorem finalJetGrid_target (places : Finset V)
    (poly : ↥places → Z → Matrix X X (MvPolynomial (MarkParam I J) F))
    (z : F) (words : W → List Z) {r : ℕ} (out : Word I J r → Matrix Y X F) (input : Matrix X Y F)
    (v : ↥places) (σ : F →+* K) (m : MarkIndex I J → K) (B : S → Matrix (Fin 2) (Fin 2) K)
    (sub : MarkParam I J → MvPolynomial (FinalParam I J S) F)
    (l : W × Y) (k : Y) (b : Word I J r) :
    let φ := (eval₂Hom σ (manyEntries m B)).comp (eval₂Hom C sub)
    eval₂Hom σ (finalJetPreimage L m B) (finalJetTranslate L (eval₂Hom C sub
      (gridPolynomial places poly z words out input v.val l k b))) =
      sliceMatrix (fun t => (poly v t).map φ) words ((z • out b).map σ) (input.map σ) l k := by
  intro φ
  rw [finalJetTranslate_target]
  exact finalJetGrid_eval places poly z words out input v σ (manyEntries m B) sub l k b

#print axioms finalJetGrid_target
#print axioms finalJetTranslate_node
#print axioms finalJetTranslate_target
#print axioms finalJetGrid_eval
end
end Q484.Signed.Direct
