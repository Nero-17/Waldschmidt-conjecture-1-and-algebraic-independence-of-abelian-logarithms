import Q484.JointCrystal.ManyPairAtlasLetterDen
namespace Q484.JointCrystal
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.HeightGrid Q484.CompareFull Q484.Mixed Q484.Local Q484.Arch Q484.Readout
open Q484.Tensor Q484.Criterion MvPolynomial NumberField
open scoped Classical
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 12000
set_option maxRecDepth 8192
variable {k d N : ℕ} [NeZero N] {β G K Vars Place : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (w : (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)

local notation "Rows" => (Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀)))
local notation "X₀" => (JetIndex d J₀ × G)

theorem manyPairAtlasMeasuredDen22
    (poly : BoundedFrequency d m → G → (Fin d → ℕ) → MvPolynomial Vars K)
    (a : BoundedFrequency d m → G → (Fin d → ℕ) → K)
    (shift : Place → Equiv.Perm G) (except : Place → BoundedFrequency d m → Finset G)
    (T U : Matrix X₀ X₀ K) (lift : Place → BoundedFrequency d m → Matrix X₀ X₀ K)
    (R costU polyCost : ℝ) (hr : 2 ≤ R) (p e s₀ c deleted : ℕ)
    (hT : ((1-T).rank : ℝ)*R^31 ≤ (Fintype.card X₀ : ℝ)*(2*(s₀:ℝ)))
    (hU : ((1-U).rank : ℝ)*R^31 ≤ (Fintype.card X₀ : ℝ)*(2*(c:ℝ)))
    (hl : ∀ v u, (lift v u).rank ≤ deleted + (1-U).rank + (1-T).rank)
    {b : ℕ} (hb : 0 < b) (hw : ∀ i, clearsGrid b (w i)) (hroot : ζ ^ N = 1) :
    let raw := fun u => productJet J₀ (a u)
    let op := fun v u => waveShear (productPerm d J₀ (shift v)) (productJet J₀ (poly u))
    let mask := fun v u => (Finset.univ (α := JetIndex d J₀)) ×ˢ except v u
    let corr := fun v => waveShear (productPerm d J₀ (shift v)) T
    let repl : Place → BoundedFrequency d m → Matrix X₀ X₀ (MvPolynomial Vars K) :=
      fun v u => eraseRows (mask v u) (op v u) *
      (corr v).map (MvPolynomial.C : K →+* MvPolynomial Vars K) + (lift v u).map MvPolynomial.C
    let t := J + full.card * (m-1)
    let n := Fintype.card (Fin k × β → G) * b ^ t * t.factorial
    (∃ E : Ideal (𝓞 K), E ≠ ⊥ ∧ normalizedLogNorm E ≤ costU + 2 * polyCost + 2 * (e:ℝ) * Real.log p ∧
      (∀ v u i j, gridIdealClear E (repl v u i j)) ∧
      (∀ u i j, IdealClears E ((raw u * U) i j))) →
    (∀ v u, ((lift v u).rank : ℝ) * R^31 ≤ (deleted:ℝ) * R^31 +
      (Fintype.card X₀ : ℝ) * (2 * (c:ℝ) + 2 * (s₀:ℝ))) ∧
    ∃ E : Ideal (𝓞 K), E ≠ ⊥ ∧ (∀ u i j, IdealClears E ((raw u * U) i j)) ∧
      let den := E * Ideal.span {(n : 𝓞 K)}
      den ≠ ⊥ ∧ normalizedLogNorm den ≤ costU + 2 * polyCost + 2 * (e:ℝ) * Real.log p + Real.log (n:ℝ) ∧
      ∀ (v : Place) (l : SingleAlphabet (Fin k × β) d m) (i j : Rows),
        gridIdealClear den (modelReplacement P full m J J₀ (fun _ => repl v) w χ ζ q l i j) := by
  intro raw op mask corr repl t n
  rintro ⟨E,hE,hcost,clear,hraw⟩
  refine ⟨?_, E,hE,hraw,?_⟩
  · intro v u
    have h : ((lift v u).rank : ℝ) ≤ (deleted:ℝ) + ((1-U).rank:ℝ) + ((1-T).rank:ℝ) := by
      exact_mod_cast hl v u
    have hmul := mul_le_mul_of_nonneg_right h (pow_nonneg (show 0 ≤ R by linarith) 31)
    rw [add_mul,add_mul] at hmul
    rw [mul_add (Fintype.card X₀ : ℝ)]
    exact hmul.trans (by rw [add_assoc]; exact add_le_add le_rfl (add_le_add hU hT))
  · intro den
    have hn : 0 < n := Nat.mul_pos (Nat.mul_pos Fintype.card_pos (pow_pos hb _)) (Nat.factorial_pos _)
    have hs : Ideal.span {(n : 𝓞 K)} ≠ ⊥ := natCast_span_ne_bot hn
    refine ⟨mul_ne_zero hE hs,?_,?_⟩
    · unfold den
      rw [manyPairAtlasMulNorm hE hs,normalizedLogNorm_natCast]
      exact add_le_add hcost le_rfl
    · intro v
      exact (chosenModelIdeal P full m J J₀ (fun _ => repl v) w χ ζ q hb hE
        (fun _ u => clear v u) hw hroot).2.2

#print axioms manyPairAtlasMeasuredDen22
end Q484.JointCrystal
