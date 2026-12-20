import Q484.Katz.Entry77FramesPriced
namespace Q484.Katz
open Q484.Division NumberField IsDedekindDomain
open Q484.CrystalFull Q484.Crystal Q484.Readout Matrix
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

open Q484.JointCrystal Q484.Criterion Q484.HeightGrid MvPolynomial
theorem Entry77Frames.directionAt {σ F K : Type} [Field F] [NumberField F] [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] [Algebra F K] [Fintype σ]
    [IsAlgClosed K] (L : Type) [Field L] [NumberField L] [Algebra F L] (p : ℕ) [hp : Fact p.Prime]
    {E₀ E : WeierstrassCurve F} {N : ℝ} {B : Matrix (Fin 2) (Fin 2) K}
    (frames : Entry77Frames (σ:=σ) N E₀ (fun _ : Unit => E) (fun _ => B))
    (hn : 0 ≤ N) (hb : B.det = 1)
    (hπ : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    letI := markedPlace_isMaximal (algebraMap F K) hp.out hπ
    letI := markedPlace_liesOver (algebraMap F K) hp.out hπ
    let D := receiveField L p (markedPlace (algebraMap F K))
    ∀ (lift : ∀ v, D v →+* K) (T : ∀ v, Matrix (Fin 2) (Fin 2) (D v)),
    (∀ v, (T v).map (lift v) = B) →
    let pt := fun v => entry77Pt (T v)
    ∀ {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)] [IsEmpty I] [IsEmpty J]
      (q : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ) {m : ℕ} (y : Node I J m),
      receivingJet q 0 B 0 0 y = pureCoordinates _ (Q484.JointCrystal.jetDirection I J K) →
      ∀ v (w : Fin (2*degreeBound q) → Col I J),
        MvPolynomial.eval (pt v) (MvPolynomial.map (algebraMap L (D v))
          (MvPolynomial.map (algebraMap ℚ L) (entry77FullPoly entry77Idx q
            (fiveShears (fun i => ((y (.inr i)).val : ℚ))) w))) =
        algebraMap L (D v) (pureCoordinates _ (Q484.JointCrystal.jetDirection I J L) w) := by
  letI := markedPlace_isMaximal (algebraMap F K) hp.out hπ
  letI := markedPlace_liesOver (algebraMap F K) hp.out hπ
  intro lift T hT
  dsimp only
  let pt := fun v => entry77Pt (T v)
  intro I J fi de ei ej q m y recv v w
  apply (lift v).injective
  rw [entry77LiftReceiving _ _ _ _ (hT v) hb q y w, recv]
  simp only [pureCoordinates,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  cases w j <;> simp [Q484.JointCrystal.jetDirection,Matrix.one_apply]
#print axioms Entry77Frames.directionAt
end Q484.Katz

namespace Q484.Katz
open Q484.Division NumberField IsDedekindDomain Q484.CrystalFull Q484.Crystal Q484.Readout
open Q484.JointCrystal Q484.Criterion Q484.HeightGrid MvPolynomial Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext Q484.Tensor
open scoped Classical
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option Elab.async false

theorem Entry77Frames.singleAt {σ F K : Type} [Field F] [NumberField F] [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] [Algebra F K] [Fintype σ]
    [IsAlgClosed K] (L : Type) [Field L] [NumberField L] [Algebra F L] (p : ℕ) [hp : Fact p.Prime]
    {E₀ E : WeierstrassCurve F} {N : ℝ} {B : Matrix (Fin 2) (Fin 2) K}
    (frames : Entry77Frames (σ:=σ) N E₀ (fun _ : Unit => E) (fun _ => B))
    (hn : 0 ≤ N) (hb : B.det = 1)
    (hπ : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    letI := markedPlace_isMaximal (algebraMap F K) hp.out hπ
    letI := markedPlace_liesOver (algebraMap F K) hp.out hπ
    let D := receiveField L p (markedPlace (algebraMap F K))
    ∀ (lift : ∀ v, D v →+* K) (T : ∀ v, Matrix (Fin 2) (Fin 2) (D v)),
    (∀ v, (T v).map (lift v) = B) →
    let pt := fun v => entry77Pt (T v)
    ∀ {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)] [IsEmpty I] [IsEmpty J]
      (q : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ) {m : ℕ} (y : Node I J m)
      {k d N' : ℕ} [NeZero N'] {β G : Type} [Fintype β] [DecidableEq β]
      [Group G] [Fintype G] [DecidableEq G]
      (enc : (Fin k → Fin d) → Fin (2 * degreeBound q) → Col I J)
      (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N') → Prop)
      [Fintype (Subtype P)] [DecidableEq (Subtype P)]
      (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (r J₁ J₀ : ℕ)
      (left : ∀ _v : ↥(primesOverFinset (markedPlace (algebraMap F K)) (𝓞 L)),
        (Fin k × β) → BoundedFrequency d r → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G)
          (MvPolynomial (MarkParam (Fin 2) Empty) L))
      (χ : (Fin k × β) → G → G →* Lˣ) (ζ : L) (freq : (Fin k × β) → G → Fin d → ZMod N')
      (left₀ : (Fin k × β) → BoundedFrequency d r → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) L)
      (H ε : ℝ),
      let h₀ := fun i => pureCoordinates _ (Q484.JointCrystal.jetDirection I J L) (enc i)
      let w := fun i => MvPolynomial.map (algebraMap ℚ L) (entry77FullPoly entry77Idx q
        (fiveShears (fun i => ((y (.inr i)).val : ℚ))) (enc i))
      let right := jetRight χ freq full J₁ J₀ (movingDirection β h₀) ζ P r
      let raw := singleLetters (RetainedBox full r J₁) (Subtype P) left₀ right
      let repl := fun v => modelReplacement P full r J₁ J₀ (left v) w χ ζ freq
      0 ≤ H → 0 ≤ ε →
      (∀ v t u i j, ‖algebraMap L (D v) (left₀ t u i j)‖ ≤ H) →
      (∀ v t u i j, localPair H ε (algebraMap L (D v) (left₀ t u i j))
        (MvPolynomial.eval (pt v) (MvPolynomial.map (algebraMap L (D v)) (left v t u i j)))) →
      (∀ v t a b, ‖algebraMap L (D v) (right t a b)‖ ≤ H) →
      (∀ v l a b, ‖algebraMap L (D v) (raw l a b)‖ ≤ H) ∧
      (receivingJet q 0 B 0 0 y = pureCoordinates _ (Q484.JointCrystal.jetDirection I J K) →
      ∀ v l a b, localPair H ε (algebraMap L (D v) (raw l a b))
        (MvPolynomial.eval (pt v) (MvPolynomial.map (algebraMap L (D v)) (repl v l a b)))) := by
  letI := markedPlace_isMaximal (algebraMap F K) hp.out hπ
  letI := markedPlace_liesOver (algebraMap F K) hp.out hπ
  intro lift T hT
  dsimp only
  let pt := fun v => entry77Pt (T v)
  have hw := frames.directionAt L p hn hb hπ lift T hT
  intro I J fi de ei ej q m y k d N' nn β G fb db gg fg dg enc P fp dp full r J₁ J₀ left χ ζ freq left₀ H ε
  intro h₀ w right raw repl hH hε hraw hleft hright
  constructor
  · intro v l a b
    cases l with
    | inl z =>
      simp only [raw,singleLetters,Sum.elim_inl,fieldOriginalShift,Matrix.of_apply]
      split_ifs
      · exact hraw v _ _ _ _
      all_goals simp [hH]
    | inr z => exact hright v z a b
  · intro recv v
    exact singlePair P full r J₁ J₀ (left v) w χ ζ freq left₀ h₀ (algebraMap L _) (pt v)
      hH hε (hleft v) (fun i => hw q y recv v (enc i)) (hright v)
#print axioms Entry77Frames.singleAt
end Q484.Katz

namespace Q484.Katz
open Q484.Division NumberField IsDedekindDomain Q484.CrystalFull Q484.Crystal Q484.Readout
open Q484.JointCrystal Q484.Criterion Q484.HeightGrid MvPolynomial Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext Q484.Tensor
open scoped Classical
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option Elab.async false

theorem Entry77Frames.pricedAt {σ F K : Type} [Field F] [NumberField F] [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] [Algebra F K] [Fintype σ]
    [IsAlgClosed K] (L : Type) [Field L] [NumberField L] [Algebra F L] (p : ℕ) [hp : Fact p.Prime]
    {E₀ E : WeierstrassCurve F} {N : ℝ} {B : Matrix (Fin 2) (Fin 2) K}
    (frames : Entry77Frames (σ:=σ) N E₀ (fun _ : Unit => E) (fun _ => B))
    (hn : 0 ≤ N) (hb : B.det = 1)
    (hπ : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    letI := markedPlace_isMaximal (algebraMap F K) hp.out hπ
    letI := markedPlace_liesOver (algebraMap F K) hp.out hπ
    let D := receiveField L p (markedPlace (algebraMap F K))
    ∀ (lift : ∀ v, D v →+* K) (T : ∀ v, Matrix (Fin 2) (Fin 2) (D v)),
    (∀ v, (T v).map (lift v) = B) →
    let pt := fun v => entry77Pt (T v)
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
  intro lift T hT
  dsimp only
  let pt := fun v => entry77Pt (T v)
  have run := frames.singleAt L p hn hb hπ lift T hT
  intro I J fi de ei ej q m y k d N' nn β G fb db gg fg dg idx P fp dp full r J₁ J₀ left χ ζ freq left₀ H ε
  intro h₀ w right raw repl hH hε hχ hζ ha price hleft
  apply run q y (k:=k) (fun i => idx ∘ i) P full r J₁ J₀ left χ ζ freq left₀ H ε hH hε
    (fun v t u i j => (hleft v t u i j).1) hleft
  intro v t a b
  refine (entry77RightNorm (algebraMap L (receiveField L p (markedPlace (algebraMap F K)) v)) χ freq full J₁ J₀ idx ζ P r hχ hζ t a b).trans ?_
  simpa only [Fintype.card_fun] using ((entry77RightReceive (β:=β) (G:=G) L p (markedPlace (algebraMap F K)) v k J₁ r full ha).trans price)
#print axioms Entry77Frames.pricedAt
end Q484.Katz




