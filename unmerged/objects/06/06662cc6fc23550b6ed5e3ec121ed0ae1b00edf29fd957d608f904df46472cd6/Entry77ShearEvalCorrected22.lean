import Q484.Katz.Entry77ShearEval
import Q484.SingleCrystal.DyadicStreamModelFiberCorrected22
import Q484.Katz.Entry77Subst
import Q484.SingleCrystal.DyadicStreamFee
import Q484.SingleCrystal.DyadicStreamFiber

namespace Q484.SingleCrystal
open Q484.HeightGrid Q484.General Q484.Local Q484.Upper Q484.Smooth Q484.Compression Q484.Tensor Q484.Readout
open Q484.CompareFull Q484.Corners Q484.TraceNext Q484.Crystal Q484.Criterion Q484.Spectral Q484.Mixed Q484.MovingCompare
open NumberField MvPolynomial
open scoped Classical
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Q484.Katz
theorem entry77ShearFiberCorrected22 {k d N : ℕ} [NeZero N] {β G K : Type} (emb : Fin 5 ↪ Entry77V) [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    {L Ξ : Type} [Field L] [Algebra L K] [Algebra L ℂ]
    (places : Finset (Ideal (𝓞 K)))
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (op : ↥places → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Entry77V K))
    (w : (Fin k → Fin d) → MvPolynomial Entry77V K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
    {c deleted : ℕ} {rightCost : ℕ} {R : ℝ} (hR : 0 < R)
    (T : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (π : ↥places → Equiv.Perm (JetIndex d J₀ × G))
    (except : ↥places → BoundedFrequency d m → Finset G)
    (lift : ↥places → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (hbad : ∀ v u, Fintype.card (JetIndex d J₀) * (except v u).card ≤ deleted)
    (ht : ((1-T).rank:ℝ)*R^31 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(rightCost:ℝ)))
    (hl : ∀ v u, ((lift v u).rank:ℝ)*R^31 ≤ (deleted:ℝ)*R^31 +
      (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(c:ℝ)+2*(rightCost:ℝ)))
    (hd : (deleted:ℝ)*R^31 ≤ Fintype.card (JetIndex d J₀ × G))
    (hc : 2+2*(c:ℝ)+4*(rightCost:ℝ) ≤ R)
    {n s m₂ size : ℕ} (expand : Ξ → List (SingleAlphabet (Fin k × β) d m))
    (hlen : ∀ a, (expand a).length ≤ n)
    (encode : Fin s × Bool → ((Fin n → ℤ) ⊕ Finset (Fin n)) → Ξ)
    {Y A I : Type} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I]
    {U r₁ : ℕ} {x bound B₁ b₁ α : ℝ}
    (hstage : 1 ≤ U) (hsize : Fintype.card A * Fintype.card I * Fintype.card Y ≤ 2^U) :
    let mask := fun v u => (Finset.univ (α := JetIndex d J₀)) ×ˢ except v u
    let repl := fun v u => eraseRows (mask v u) (op v u) * (waveShear (π v) T).map
      (C : K →+* MvPolynomial Entry77V K) + (lift v u).map C
    let Rows := Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
    let loss := ⌊(Fintype.card Rows:ℝ)/R^30⌋₊
    let letters := fun v => modelReplacement P full m J J₀ (fun _ => repl v) w χ ζ q
    let base := fun v (node : Entry77V → Fin size) a =>
      (modelReplacement P full m J J₀ (fun _ => op v) w χ ζ q a).map (eval (entry77ShearPt emb node))
    (∀ v node (φ : K →ₐ[L] ℂ),
      OrbitFiber (m₂:=m₂) (fun l => ((expand l).map (base v node)).prod) φ.toRingHom encode Y A I U
        (r₁ + (waveIndices x).card * (n * (3 * 2^n) * (n*loss))) x bound B₁ b₁ α) →
    let polyL := fun v a => ((expand a).map (fun j => (letters v j).map (entry77Subst emb))).prod
    ∀ v ∈ places, ∀ (node : Entry77V → Fin size) (φ : K →ₐ[L] ℂ),
      OrbitFiber (m₂:=m₂) (fun l => (streamLetters places polyL v l).map (eval (fun i => ((node i).val : K))))
        φ.toRingHom encode Y A I U r₁ x bound B₁ b₁ α := by
  intro mask repl Rows loss letters base fiber
  refine streamFiber places (fun v j => (letters v j).map (entry77Subst emb)) expand hlen encode hstage hsize
    (fun _ => Equiv.refl _) loss base ?_ fiber
  intro v node j
  have he : waveShear (Equiv.refl _) (base v node j) = base v node j := by
    ext i l : 1
    rfl
  rw [he,entry77ShearMatrix]
  exact streamModelFeeCorrected22 (s₀:=rightCost) P full m J J₀ (op v) w χ ζ q (entry77ShearPt emb node)
    hR T (π v) (mask v) (lift v) (fun u => by simpa [mask] using hbad v u) ht (hl v) hd hc j

#print axioms entry77ShearFiberCorrected22


end Q484.SingleCrystal


