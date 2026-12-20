import Q484.MixedFull.ProductJetEnvelope
import Q484.MixedFull.TrimEnvelope
import Q484.MixedFull.TorusJetPolynomial

namespace Q484.Mixed
open Q484.Local Q484.Smooth MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

theorem torusBeforeLift {F I G U T Ω S : Type} [Fintype U] [Fintype T] [Field F] [NumberField F]
    [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    {d J : ℕ} (places : Finset S) (K : ↥places → Type) [∀ v, NontriviallyNormedField (K v)] [∀ v, CompleteSpace (K v)] [∀ v, CharZero (K v)]
    [∀ v, IsUltrametricDist (K v)]
    (embed : ∀ v, F →+* K v) (vec : ∀ v, U → K v) (logT : ∀ v, T → K v)
    (e : I ≃ JetIndex d J × G) (shift : S → Equiv.Perm G)
    (a : Ω → G → (Fin d → ℕ) → F)
    (P : Ω → G → (Fin d → ℕ) → MvPolynomial (U ⊕ T) F)
    (p N cut : ℕ) (prime : p.Prime) (hN : ¬p ∣ N)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hsmall : ∀ v, ‖(p : K v)‖ < 1) (hrp : ∀ v, r^(p-1) ≤ ‖(p : K v)‖)
    (hu : ∀ v i, ‖logT v i‖ ≤ r/2) (row : G → ℕ)
    (ζ y₀ : G → T → Fˣ) (hζ : ∀ y i, (ζ y i : F)^N = 1)
    (hy : ∀ v y i, embed v (y₀ y i : F) =
      NormedSpace.exp (((row (shift v.val y) : K v) / N) * logT v i) * embed v (ζ (shift v.val y) i : F))
    (χ : Ω → T → ℤ) (w : Ω → G → Fin d → F)
    (W : Ω → G → Fin d → MvPolynomial (U ⊕ T) F)
    (proj trim : Matrix (JetIndex d J × G) (JetIndex d J × G) F)
    (except : ↥places → Ω → Finset G) (deleted degree D₁ D₂ : ℕ)
    (H prec cost limit A B ε H₁ H₂ H₃ : ℝ)
    (hD : D₁+(cut+J*D₂) ≤ degree) (herr : max (ε*B) (A*(B*(1/2:ℝ)^(cut+1))) ≤ (2:ℝ)^(-40*prec))
    (hp : ∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ D₁)
    (hw : ∀ u y i, (W u y i).totalDegree ≤ D₂)
    (hbad : ∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) :
    let point := fun v => Sum.elim (vec v) (logT v)
    let b := fun u y => torusJet (y₀ y) (χ u) (w u y)
    let Q := fun u y j => torusJetPolynomial U (row y) N (ζ y) (χ u) (W u y) j cut
    let Y := JetIndex d J × G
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
  intro point b Q Y π Z raw φ sample ha hW hb hz arch hP hQ htrim hcost hc
  have hq : ∀ u y j, (∑ i, j i) ≤ J → (Q u y j).totalDegree ≤ cut+J*D₂ :=
    fun u y j hj => torusJetPolynomial_degree _ _ _ _ _ _ _ hj (hw u y)
  have env := productJetEnvelope P Q D₁ (cut+J*D₂) H₁ H₂ hp hq hP hQ
  refine productBeforeLift places K embed point e shift a b P Q proj trim except deleted degree
    D₁ (cut+J*D₂) H prec cost limit A B ε (B*(1/2:ℝ)^(cut+1)) hD herr hp hq hbad
    ha ?_ hz arch ((trimEnvelope raw trim env htrim).mono (fun _ h => h) hcost) hc
  intro v u y _ j hj
  exact torusJetPolynomial_close (embed v) prime (hsmall v) hr hr1 (hrp v)
    (vec v) (logT v) (hu v) (χ u) hN (row (shift v.val y)) (ζ (shift v.val y))
    (hζ _) (y₀ y) (hy v y) (w u y) (W u (shift v.val y)) j cut (hb v u y j hj) (hW v u y)

#print axioms torusBeforeLift
end Q484.Mixed

