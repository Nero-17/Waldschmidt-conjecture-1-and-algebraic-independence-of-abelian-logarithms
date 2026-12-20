import Q484.MixedFull.CenterCharacter
import Q484.MixedFull.TorusBeforeLift
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Q484.Geometry Q484.Readout Q484.General
namespace Q484.Mixed
open Q484.Local Q484.Smooth MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

theorem markedProductBeforeLift {K₀ F I U T Ω S : Type} [Fintype U] [Fintype T] [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Field K₀] [Algebra K₀ F]
    {A₀ : AbelianVariety K₀} {E : VectorExtension A₀} {N : ℕ} [NeZero N] [DecidableEq (FullGrid (U ⊕ T) N)]
    {d J : ℕ} (places : Finset S) (K : ↥places → Type) [∀ v, NontriviallyNormedField (K v)] [∀ v, CompleteSpace (K v)] [∀ v, CharZero (K v)]
    [∀ v, IsUltrametricDist (K v)]
    [∀ v, Algebra K₀ (K v)] (σ : ∀ v, F →ₐ[K₀] K v) (vec : ∀ v, U → K v) (logT : ∀ v, T → K v)
    (e : I ≃ JetIndex d J × (FullGrid (U ⊕ T) N)) (offset : S → U ⊕ T → ZMod N)
    (label : (U ⊕ T → ZMod N) →+ vectorPoints E T F)
    (q : vectorPoints E T F) (z : ∀ v, vectorPoints E T (K v))
    (a : Ω → (FullGrid (U ⊕ T) N) → (Fin d → ℕ) → F)
    (P : Ω → (FullGrid (U ⊕ T) N) → (Fin d → ℕ) → MvPolynomial (U ⊕ T) F)
    (p cut : ℕ) (prime : p.Prime) (hN : ¬p ∣ N)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hsmall : ∀ v, ‖(p : K v)‖ < 1) (hrp : ∀ v, r^(p-1) ≤ ‖(p : K v)‖)
    (hu : ∀ v i, ‖logT v i‖ ≤ r/2)
    (hrow : ∀ v (j : ℕ) x, receivingVector E T (σ v) (j • q + label x) =
      j • z v + receivingVector E T (σ v) (label (x + j • offset v.val)))
    (hexp : ∀ v (j : Fin N) i, ((j.val • z v).2.toMul i : K v) =
      NormedSpace.exp (((j.val : K v) / N) * logT v i))
    (χ : Ω → T → ℤ) (w : Ω → (FullGrid (U ⊕ T) N) → Fin d → F)
    (W : Ω → (FullGrid (U ⊕ T) N) → Fin d → MvPolynomial (U ⊕ T) F)
    (proj trim : Matrix (JetIndex d J × (FullGrid (U ⊕ T) N)) (JetIndex d J × (FullGrid (U ⊕ T) N)) F)
    (except : ↥places → Ω → Finset (FullGrid (U ⊕ T) N)) (deleted degree D₁ D₂ : ℕ)
    (H prec cost limit A B ε H₁ H₂ H₃ : ℝ)
    (hD : D₁+(cut+J*D₂) ≤ degree) (herr : max (ε*B) (A*(B*(1/2:ℝ)^(cut+1))) ≤ (2:ℝ)^(-40*prec))
    (hp : ∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ D₁)
    (hw : ∀ u y i, (W u y i).totalDegree ≤ D₂)
    (hbad : ∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) :
    let embed := fun v => (σ v).toRingHom
    let shift := fun s => (markAddEquiv (offset s)).toEquiv
    let row := fun y : (FullGrid (U ⊕ T) N) => y.1.val
    let ζ := fun y : (FullGrid (U ⊕ T) N) => (label y.2.1).2.toMul
    let y₀ := fun y : (FullGrid (U ⊕ T) N) => (y.1.val • q + label y.2.1).2.toMul
    let point := fun v => Sum.elim (vec v) (logT v)
    let b := fun u y => torusJet (y₀ y) (χ u) (w u y)
    let Q := fun u y j => torusJetPolynomial U (row y) N (ζ y) (χ u) (W u y) j cut
    let Y := JetIndex d J × (FullGrid (U ⊕ T) N)
    let π := fun v => productPerm d J (shift v)
    let Z := fun u => productJet J (fun y => jetConvolution (a u y) (b u y))
    let raw := fun u => productJet J (fun y => jetConvolution (P u y) (Q u y))
    let φ := fun v => (eval (point v)).comp (MvPolynomial.map (embed v))
    let sample := fun (v : ↥places) u => ((waveShear (π v.val) (raw u)).map
      (MvPolynomial.map (embed v))).map (eval (point v))
    (∀ v u y, y ∉ except v u → ∀ j, (∑ i, j i) ≤ J →
      ‖embed v (a u y j) - φ v (P u (shift v.val y) j)‖ ≤ ε ∧
      ‖φ v (P u (shift v.val y) j)‖ ≤ A) →
    (∀ v u y i, φ v (W u (shift v.val y) i) = embed v (w u y i)) →
    (∀ v u y (j : Fin d → ℕ), (∑ i, j i) ≤ J →
      ‖∏ i, ((embed v (w u y i)) ^ j i / ((j i).factorial : K v))‖ ≤ B) →
    (∀ v u i j, ‖embed v ((Z u * proj) i j)‖ ≤ (2:ℝ)^H) →
    (∀ u (σ : F →+* ℂ) i j d,
      ‖σ (((raw u * trim.map (C : F →+* MvPolynomial (U ⊕ T) F) : Matrix Y Y (MvPolynomial (U ⊕ T) F)) i j).coeff d)‖ ≤ (2:ℝ)^limit) →
    jointEnvelope (K := F) (fun z => ∃ u y j, (∑ i, j i) ≤ J ∧ ∃ m, (P u y j).coeff m = z) H₁ →
    jointEnvelope (K := F) (fun z => ∃ u y j, (∑ i, j i) ≤ J ∧ ∃ m, (Q u y j).coeff m = z) H₂ →
    jointEnvelope (K := F) (fun z => ∃ i j, trim i j = z) H₃ →
    H₁ + H₂ + Real.log (((Fintype.card (JetIndex d (J+1)) : ℝ) + 1) *
      ((D₁ : ℝ) + 1) ^ Fintype.card (U ⊕ T)) + H₃ + Real.log ((Fintype.card Y : ℝ) + 1) ≤ cost →
    (∀ v u i j, ‖(sample v u * (waveShear (π v.val) trim).map (embed v)) i j‖ ≤ (2:ℝ)^H) →
    let perm := fun v => (e.trans (π v)).trans e.symm
    let raw' := fun u => (raw u).submatrix e e
    let Z' := fun u => (Z u).submatrix e e
    let proj' := proj.submatrix e e
    let trim' := trim.submatrix e e
    let sample' := fun (v : ↥places) u => ((waveShear (perm v.val) (raw' u)).map
      (MvPolynomial.map (embed v))).map (eval (point v))
    let corrected := fun s : ↥places × Ω =>
      waveShear (perm s.1.val) (raw' s.2) * (waveShear (perm s.1.val) trim').map (C : F →+* MvPolynomial (U ⊕ T) F)
    ∃ original : ∀ v, Ω → Matrix I I (K v),
    (∀ u, (Z u * proj).submatrix e e = Z' u * proj') ∧
    (∀ u i j, (raw' u i j).totalDegree ≤ degree) ∧
    (∀ v u, ((Z' u).map (embed v) - original v u).rank ≤ deleted) ∧
    (∀ v u i j, ‖embed v ((Z' u * proj') i j)‖ ≤ (2:ℝ)^H) ∧
    (∀ u (σ : F →+* ℂ) i j d,
      ‖σ (((raw' u * trim'.map (C : F →+* MvPolynomial (U ⊕ T) F) : Matrix I I (MvPolynomial (U ⊕ T) F)) i j).coeff d)‖ ≤ (2:ℝ)^limit) ∧
    (∀ v u i j, ‖(original v u - sample' v u) i j‖ ≤ (2:ℝ)^(-40*prec)) ∧
    (∀ v u i j, ‖(sample' v u * (waveShear (perm v.val) trim').map (embed v)) i j‖ ≤ (2:ℝ)^H) ∧
    jointEnvelope (K := F) (fun z => ∃ s i j d, (corrected s i j).coeff d = z) cost ∧
    (1-proj').rank = (1-proj).rank ∧ (1-trim').rank = (1-trim).rank := by
  intro embed shift row ζ y₀
  intro point b Q Y π Z raw φ sample ha hW hb hz arch hP hQ htrim hcost hc
  have result := torusBeforeLift places K embed vec logT e shift a P p N cut prime hN r hr hr1
    hsmall hrp hu row ζ y₀ (fun y => labelCharacterRoot label y.2.1)
    (fun v y i => centerCharacter (σ v) label q (z v) (offset v.val) (logT v)
      (hrow v) (hexp v) y i) χ w W proj trim except deleted degree D₁ D₂
    H prec cost limit A B ε H₁ H₂ H₃ hD herr hp hw hbad
    ha hW hb hz arch hP hQ htrim hcost hc

  intro perm raw' Z' proj' trim' sample' corrected
  obtain ⟨original, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := result
  exact ⟨original, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩
#print axioms markedProductBeforeLift
end Q484.Mixed
