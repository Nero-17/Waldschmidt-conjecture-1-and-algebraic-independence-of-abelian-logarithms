import Q484.SingleCrystal.ManyPairConditionalReceive
import Q484.SingleCrystal.StreamDirectionCanonicalFixed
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
    (P : (↥(allSelections (Fin (2*r)) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β))) (m J₁ J₀ : ℕ)
    (χ : (Fin (2*r) × β) → G → G →* Kˣ) (ζ : K) (q : (Fin (2*r) × β) → G → Fin d → ZMod N)



open Q484.JointCrystal Q484.CrystalFull

theorem manyPairCanonicalFamily [Finite I] [Fintype J] [DecidableEq J]
    {ι : Type} [Fintype ι] [DecidableEq ι] (e : Fin d ≃ Letter ι)
    (lift : ι × Fin 5 ↪ MarkParam I J)
    (f : MvPolynomial (Empty ⊕ Slots ι) ℚ)
    {E : Type} [Field E] [CharZero E] (B₀ : ι → Q484.CrystalFull.Frame E) (hb : ∀ j, (B₀ j).det = 1)
    (anchor : ι → Fin 5 → ℕ) (ha : manyAnchorValue f anchor ≠ 0) :
    ∃ (bound den deg : ℕ) (mass : ℝ) (z : MarkParam I J → E),
      0 < den ∧ (∀ i j, anchor i j ≤ bound) ∧
      (∀ i, fiveShears (fun j => z (lift (i,j))) = B₀ i) ∧
      ∀ {D : ℕ} (a : ManyNode ι D), manyNodeNat a = anchor →
      let dataW := streamDirectionGrid e lift r f a K
      let receiving := manyReceivingJet r B₀ a (aeval (manyEntries Empty.elim B₀) f) (manyGridValueOver E f a) =
        pureCoordinates (2*r) (manyDirection ι E)
      dataW.denominator = den ∧ dataW.degree = deg ∧ dataW.mass = mass ∧
      ∀ (left : (Fin (2*r) × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial (MarkParam I J) K))
      (left₀ : (Fin (2*r) × β) → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {F : Type} [NormedField F] [CharZero F] [IsUltrametricDist F]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (σ : K →+* F) (incl : E →+* F)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hraw : ∀ s u i j, ‖σ (left₀ s u i j)‖ ≤ B)
    (hleft : receiving → ∀ s u i j, localPair B ε (σ (left₀ s u i j))
      (eval (incl ∘ z) (MvPolynomial.map σ (left s u i j))))
    (hχ : ∀ s, Function.Injective (χ s)) (hroot : ζ ^ N = 1)
    (hden : ((Fintype.card (Fin (2*r) × β → G) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ≤ B),
    let raw := singleLetters (RetainedBox full m J₁) (Subtype P) left₀
      (jetRight χ q full J₁ J₀ (movingDirection β
        (fun v => pureCoordinates (2*r) (Q484.JointCrystal.manyDirection ι K ∘ e) v)) ζ P m)
    (∀ l i j, ‖σ (raw l i j)‖ ≤ B) ∧
    (receiving → ∀ l i j, localPair B ε (σ (raw l i j))
      (eval (incl ∘ z) (MvPolynomial.map σ (modelReplacement P full m J₁ J₀ left
        dataW.coeff χ ζ q l i j)))) := by


  obtain ⟨bound,den,deg,mass,z,hd,hs,hz,_,params⟩ :=
    streamDirectionCanonicalFixed e lift r f B₀ hb anchor ha 0
  refine ⟨bound,den,deg,mass,z,hd,hs,hz,?_⟩
  intro D a hy dataW receiving
  obtain ⟨_,hden,hdeg,hmass,hw⟩ := (params a hy).2 K
  refine ⟨hden,hdeg,hmass,?_⟩
  intro left left₀ F _ _ _ p _ _ σ incl B ε hB hε hraw hleft hχ hroot hsize
  exact manyPairConditionalReceive P full m J₁ J₀ left χ ζ q e left₀ p σ incl z dataW receiving
    (fun hr => hw hr σ incl) hB hε hraw hleft hχ hroot hsize

#print axioms manyPairCanonicalFamily
end
end Q484.CompareFull
