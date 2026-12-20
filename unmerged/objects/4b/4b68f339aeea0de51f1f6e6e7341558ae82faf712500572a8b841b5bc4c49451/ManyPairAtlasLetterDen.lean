import Q484.JointCrystal.ManyPairAtlasReplDen
namespace Q484.JointCrystal
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.HeightGrid Q484.CompareFull Q484.Mixed Q484.Local Q484.Arch Q484.Readout
open Q484.Tensor Q484.Criterion MvPolynomial NumberField
open scoped Classical
set_option maxHeartbeats 350000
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

theorem manyPairAtlasLetterDen
    (poly : Place → BoundedFrequency d m → G → (Fin d → ℕ) → MvPolynomial Vars K)
    (π : Place → Equiv.Perm X₀) (mask : Place → BoundedFrequency d m → Finset X₀)
    (corr : Matrix X₀ X₀ K) (lift : Place → BoundedFrequency d m → Matrix X₀ X₀ K)
    {D E L : Ideal (𝓞 K)} (hd : D ≠ ⊥) (he : E ≠ ⊥) (hl : L ≠ ⊥)
    (hpoly : ∀ v u y t, (∑ i,t i) ≤ J₀ → gridIdealClear D (poly v u y t))
    (hcorr : ∀ i j, IdealClears E (corr i j))
    (hlift : ∀ v u i j, IdealClears L (lift v u i j))
    {c : ℕ} (hc : 0 < c) (hw : ∀ i, clearsGrid c (w i)) (hroot : ζ ^ N = 1) :
    let repl := fun v u => eraseRows (mask v u) (waveShear (π v) (productJet J₀ (poly v u))) *
      (waveShear (π v) corr).map (MvPolynomial.C : K →+* MvPolynomial Vars K) + (lift v u).map MvPolynomial.C

    let T := J + full.card * (m-1)
    let n := Fintype.card (Fin k × β → G) * c ^ T * T.factorial
    let den := D*E*L * Ideal.span {(n : 𝓞 K)}
    den ≠ ⊥ ∧ normalizedLogNorm den =
      normalizedLogNorm D + normalizedLogNorm E + normalizedLogNorm L + Real.log (n:ℝ) ∧
    ∀ (v : Place) (l : SingleAlphabet (Fin k × β) d m) (i j : Rows), gridIdealClear den (modelReplacement P full m J J₀ (fun _ => repl v) w χ ζ q l i j) := by
  intro repl T n den
  have hde := mul_ne_zero hd he
  have hall := mul_ne_zero hde hl
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos Fintype.card_pos (pow_pos hc _)) (Nat.factorial_pos _)
  have hsp : Ideal.span {(n : 𝓞 K)} ≠ ⊥ := natCast_span_ne_bot hn
  refine ⟨mul_ne_zero hall hsp,?_,?_⟩
  · unfold den
    rw [manyPairAtlasMulNorm hall hsp,manyPairAtlasMulNorm hde hl,manyPairAtlasMulNorm hd he,
      normalizedLogNorm_natCast]
  · intro v
    exact (chosenModelIdeal P full m J J₀ (fun _ => repl v) w χ ζ q hc hall
      (fun _ u => manyPairAtlasReplDen (poly v u) (π v) (mask v u) corr (lift v u)
        (hpoly v u) hcorr (hlift v u)) hw hroot).2.2

#print axioms manyPairAtlasLetterDen
end Q484.JointCrystal


