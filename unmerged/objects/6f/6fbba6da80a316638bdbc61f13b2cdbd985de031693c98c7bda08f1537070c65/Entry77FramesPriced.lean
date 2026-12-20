import Q484.Katz.Entry77FramesSingle
import Q484.Katz.Entry77RightNorm
import Q484.Katz.Entry77RightPrice
namespace Q484.Katz
open Q484.Division NumberField IsDedekindDomain Q484.CrystalFull Q484.Crystal Q484.Readout
open Q484.JointCrystal Q484.Criterion Q484.HeightGrid MvPolynomial Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext Q484.Tensor
open scoped Classical
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option Elab.async false

theorem Entry77Frames.priced {σ F K : Type} [Field F] [NumberField F] [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] [Algebra F K] [Fintype σ]
    [IsAlgClosed K] (L : Type) [Field L] [NumberField L] [Algebra F L] (p : ℕ) [hp : Fact p.Prime]
    {E₀ E : WeierstrassCurve F} {N : ℝ} {B : Matrix (Fin 2) (Fin 2) K}
    (frames : Entry77Frames (σ:=σ) N E₀ (fun _ : Unit => E) (fun _ => B))
    (hn : 0 ≤ N) (hb : B.det = 1)
    (hπ : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    letI := markedPlace_isMaximal (algebraMap F K) hp.out hπ
    letI := markedPlace_liesOver (algebraMap F K) hp.out hπ
    let D := receiveField L p (markedPlace (algebraMap F K))
    ∃ pt : ∀ v, MarkParam (Fin 2) Empty → D v,
    ∀ {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)] [IsEmpty I] [IsEmpty J]
      (q : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ) {m : ℕ} (y : Node I J m),
      let k := 2 * degreeBound q
      ∀ {d N' : ℕ} [NeZero N'] {β G : Type} [Fintype β] [DecidableEq β]
      [Group G] [Fintype G] [DecidableEq G]
      (idx : Fin d → Col I J)
      (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N') → Prop)
      [Fintype (Subtype P)] [DecidableEq (Subtype P)]
      (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (r J₁ J₀ : ℕ)
      (left : ∀ _v : ↥(primesOverFinset (markedPlace (algebraMap F K)) (𝓞 L)),
        (Fin k × β) → BoundedFrequency d r → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G)
          (MvPolynomial (MarkParam (Fin 2) Empty) L))
      (χ : (Fin k × β) → G → G →* Lˣ) (ζ : L) (freq : (Fin k × β) → G → Fin d → ZMod N')
      (left₀ : (Fin k × β) → BoundedFrequency d r → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) L)
      (H ε : ℝ),
      let h₀ := fun i : Fin k → Fin d => pureCoordinates _ (Q484.JointCrystal.jetDirection I J L) (idx ∘ i)
      let w := fun i : Fin k → Fin d => MvPolynomial.map (algebraMap ℚ L) (entry77FullPoly entry77Idx q
        (fiveShears (fun i => ((y (.inr i)).val : ℚ))) (idx ∘ i))
      let right := jetRight χ freq full J₁ J₀ (movingDirection β h₀) ζ P r
      let raw := singleLetters (RetainedBox full r J₁) (Subtype P) left₀ right
      let repl := fun v => modelReplacement P full r J₁ J₀ (left v) w χ ζ freq
      0 ≤ H → 0 ≤ ε →
      (∀ t, Function.Injective (χ t)) → ζ ^ N' = 1 → (¬ p ∣ Fintype.card G) →
      (2:ℝ)^(Real.logb 2 p * ((J₁ + full.card * (r-1) : ℕ) : ℝ)) ≤ H →
      (∀ v t u i j, localPair H ε (algebraMap L (D v) (left₀ t u i j))
        (MvPolynomial.eval (pt v) (MvPolynomial.map (algebraMap L (D v)) (left v t u i j)))) →

      (∀ v l a b, ‖algebraMap L (D v) (raw l a b)‖ ≤ H) ∧
      (receivingJet q 0 B 0 0 y = pureCoordinates _ (Q484.JointCrystal.jetDirection I J K) →
      ∀ v l a b, localPair H ε (algebraMap L (D v) (raw l a b))
        (MvPolynomial.eval (pt v) (MvPolynomial.map (algebraMap L (D v)) (repl v l a b)))) := by
  letI := markedPlace_isMaximal (algebraMap F K) hp.out hπ
  letI := markedPlace_liesOver (algebraMap F K) hp.out hπ
  obtain ⟨pt,run⟩ := frames.single L p hn hb hπ
  refine ⟨pt,?_⟩
  intro I J fi de ei ej q m y k d N' nn β G fb db gg fg dg idx P fp dp full r J₁ J₀ left χ ζ freq left₀ H ε
  intro h₀ w right raw repl hH hε hχ hζ ha price hleft
  apply run q y (k:=k) (fun i => idx ∘ i) P full r J₁ J₀ left χ ζ freq left₀ H ε hH hε
    (fun v t u i j => (hleft v t u i j).1) hleft
  intro v t a b
  refine (entry77RightNorm (algebraMap L (receiveField L p (markedPlace (algebraMap F K)) v)) χ freq full J₁ J₀ idx ζ P r hχ hζ t a b).trans ?_
  simpa only [Fintype.card_fun] using ((entry77RightReceive (β:=β) (G:=G) L p (markedPlace (algebraMap F K)) v k J₁ r full ha).trans price)
#print axioms Entry77Frames.priced
end Q484.Katz

