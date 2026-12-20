import Q484.MixedFull.ProductGridBox
import Q484.MixedFull.MarkedTorusSymbol
import Q484.ChartPhysical.DivisionGridBox
namespace Q484.Mixed
open Q484.FourierCut Q484.Arch Q484.Smooth Q484.Local Q484.ChartPhysical MvPolynomial Filter Topology
open scoped Classical
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {d N J m L H bits R : ℕ} [NeZero N] {F A U T : Type} [Fintype U] [Fintype T] [Field F] [Fintype A] [DecidableEq A]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "X" => JetIndex d J × G
local notation "I" => JetIndex d J × (Fin d → Fin N)
local notation "Y" => JetIndex d J × A

theorem markedTorusGridBox (τ : F →+* ℂ) (x : (U ⊕ T) → F)
    (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (M V : Matrix (Fin d) (Fin d) ℂ) (hVM : V * M = 1)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (e : G ≃ A) (s perm : Equiv.Perm A) (flat : A → Fin d → Fin N)
    (hp : ∀ y : G, flat (perm (s (e y))) = residuePoint (g.val.mulVec y.toAdd))
    (P : A → (Fin d → ℕ) → MvPolynomial (U ⊕ T) F)
    (row : A → ℕ) (ζ : A → T → Fˣ) (a : T → ℤ) (t : Fin d)
    (w : Fin d → F) (order : ℕ) (s₀ L₀ : (Fin d → ℂ) →L[ℂ] ℂ)
    (chart cut : Finset A)
    (hc : chart.card * R^40 ≤ Fintype.card A) (ht : cut.card * R^40 ≤ Fintype.card A)
    {Ω : Set (Fin d → ℝ)} {η ε W : ℝ}
    (f : (Fin d → ℂ) → ℂ)
    (hjet : retainedJets Ω η L H bits J (symbolDirections M)
      (f * markedTorusSymbol s₀ L₀ (∑ r, (a r : ℂ) * τ (x (.inr r))) order))
    (ht₀ : ∀ i, s₀ (symbolDirections M i) = if i=t then 1 else 0)
    (hw : ∀ i, L₀ (symbolDirections M i) =
      τ (w i) - if i=t then ∑ r, (a r : ℂ) * τ (x (.inr r)) else 0)
    (hε : (Fintype.card X:ℝ)*(1/2:ℝ)^bits ≤ ε)
    (hW : (2*(m:ℝ)^2+1)^d * 2^H ≤ W)
    (htube : ∀ y ∉ cut, 3 * η ≤ Metric.infDist (gridPoint (flat y)) Ωᶜ)
    (hg : ∀ y ∉ chart, 3 * η ≤ Metric.infDist (gridPoint (flat (perm y))) Ωᶜ →
      let c := fun j => (gridPoint (flat (perm y)) j : ℂ)
      s₀ c = (row y : ℂ) / N ∧ Complex.exp (L₀ c) = ∏ i, τ (ζ y i : F) ^ a i ∧
      AnalyticAt ℂ f c ∧
      (∀ᶠ z in 𝓝 (0 : Fin d → ℂ), HasSum (fun k => τ (eval x (P y k)) * ∏ i, z i ^ k i)
        (f (c + ∑ i, z i • symbolDirections M i)))) :
    let Q := fun y => correctedTorusJet U (row y) N (ζ y) a t (markedWeight U a t w) order
    let p := Equiv.prodCongr (Equiv.refl (JetIndex d J)) e
    let raw := productJet J (fun y => jetConvolution (P y) (Q y))
    let left := (waveShear ((p.trans (productPerm d J s)).trans p.symm) (raw.submatrix p p)).map (eval x)
    let basis := signedColumns J (fun y : G => gridPoint (residuePoint (g.val.mulVec y.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧ inv * (left.map τ - err) * basis = B + Z ∧
      (∀ i j, frequencyBox L R i ≠ frequencyBox L R j → B i j = 0) ∧
      Z.rank * R^31 ≤ (2*d+2) * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W := by
  intro Q
  refine productGridBox τ x g M V hVM hl hr hn hm e s perm flat hp P Q chart cut hc ht
    f _ hjet hε hW htube ?_
  intro y hy hy'
  obtain ⟨hs,hL,hf,hP⟩ := hg y hy hy'
  exact ⟨hf, markedTorusSymbol_analytic _ _ _ _ _, hP,
    Eventually.of_forall (markedTorusSymbol_series τ x (row y) N (ζ y) a t w order
      (symbolDirections M) _ s₀ L₀ hs hL ht₀ hw)⟩
#print axioms markedTorusGridBox
end Q484.Mixed
