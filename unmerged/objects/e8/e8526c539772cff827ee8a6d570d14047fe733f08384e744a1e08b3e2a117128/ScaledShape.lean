import Q484.ExtensionsFull.ScaledCorrected
import Q484.ExtensionsFull.ScaleShape
import Q484.ExtensionsFull.Shape
namespace Q484.ExtensionsFull
open Q484.NodeVary Q484.MovingCompare
open Q484.Upper Q484.Main Q484.Corners Q484.Stopping
open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout Q484.Scales Q484.Criterion Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

open NumberField MvPolynomial
open Q484.General Q484.Local
private theorem shapeCardFin {a r H s D A : ℕ}
    (h : 0 < a ∧ 0 < r ∧ 0 < H ∧
      Real.logb 2 ((a:ℝ)*r*H) ≤ (s:ℝ) + Real.logb 2 D + 1/(A:ℝ)^201 ∧
      7 + 600 * Real.logb 2 A ≤ (s:ℝ) - Real.logb 2 a - 2 * Real.logb 2 H ∧
      (⌊(a:ℝ)*r*H*((A:ℝ)^500)⁻¹⌋₊:ℝ) / ((a:ℝ)*r*H) ≤ ((A:ℝ)^500)⁻¹) :
    let a' := Fintype.card (Fin a)
    let r' := Fintype.card (Fin r)
    let ρ := ⌊(a':ℝ)*r'*H*((A:ℝ)^500)⁻¹⌋₊
    0 < a' ∧ 0 < r' ∧ 0 < H ∧
      Real.logb 2 ((a':ℝ)*r'*H) ≤ (s:ℝ) + Real.logb 2 D + 1/(A:ℝ)^201 ∧
      7 + 600 * Real.logb 2 A ≤ (s:ℝ) - Real.logb 2 a' - 2 * Real.logb 2 H ∧
      (ρ:ℝ) / ((a':ℝ)*r'*H) ≤ ((A:ℝ)^500)⁻¹ := by
  simpa only [Fintype.card_fin] using h

set_option backward.isDefEq.respectTransparency false in
theorem scaledShapeFiber {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) (η : ℝ) (hη : 0 < η)
    (j d : ℕ) (hj : 2 ≤ j) (C z a₀ : ℝ) (hz : 2*((j:ℝ)+65) ≤ z) (ha₀ : 0 < a₀) (heq : a₀ = exponent d j) (hd : 0 < d) (e : ℕ) (power : ℝ) (hp : 0 ≤ power) (power' : ℝ) (hp' : power < power')
    (widthExp massExp origExp finalExp rankConst : ℝ)
    (hw : widthExp + 20 ≤ C) (horig : 0 ≤ origExp) (hmass : massExp+1 ≤ 10*z)
    (hfinal : max origExp power + 2 ≤ finalExp) (cc : ℕ)
    {n : ℕ} (eqv : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n)) :
    ∀ᶠ i in atTop, 
    let M := seq i
    let R := smoothR M
    let A := auxU j M
    let N := M^j
    let x := gridY M
    let J := jetOrder M
    let b := d^j
    let β := Fin ⌈X M^3⌉₊
    let k := j*(⌈X M^3⌉₊*d)
    let J₀ := M*⌈R⌉₊^(j+65)
    let G := Multiplicative (FullGrid (Fin n) N)
    ∀ [NeZero N] [Nonempty β] [Nonempty (Fin j)]
      (S₀ : AddSubgroup ((Fin j → Letter (Fin n)) → ZMod N)), S₀.index = M →
      (Fin k ≃ Fin j × β × Fin d) →
    let P₀ := allowedLabels β (S₀.map (targetEquiv N (targetWord j eqv)).toAddMonoidHom : Set ((Fin j → Fin d) → ZMod N))
    let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin d))ᶜ)
    let W₀ := (Fin j × β → JetIndex d J₀)
    let W := (P₁ → ZMod N) × W₀
    let full := collapsedFull P₁ (Fin j → β)
    let X := Subtype P₀ × ((RetainedBox full M J × (Fin j × β → G)) × W₀)
    let total := b*full.card
    let ℓ := gridS j M
    let s := total*ℓ
    let Ξ := (Fin s × Bool) × ((Fin j → ℤ) ⊕ Finset (Fin j))
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    let V₀ := A*((waveIndices x).card+1)
    let tol := (2:ℝ)^(-3*precision a₀ M (deg i)*R^power)
    let H := Fintype.card Y
    let D := Fintype.card (sliceData H total N ℓ)
    let T := Real.log D + Real.log H + 1 + 7*Real.log 2 + 600*Real.log A
    let r := ⌈Real.exp T⌉₊
    let a := uniformActive (N^total) r V₀
    let a' := Fintype.card (Fin a)
    let r' := Fintype.card (Fin r)
    let ρ := ⌊(a':ℝ)*r'*H*((A:ℝ)^500)⁻¹⌋₊
    1 ≤ A ∧ j*(3*2^j) ≤ A ∧ 0 < D ∧ ((s:ℝ) + Real.logb 2 D ≤ (A:ℝ)/2) ∧ s ≤ A ∧
    (0 < a' ∧ 0 < r' ∧ 0 < H ∧
      Real.logb 2 ((a':ℝ)*r'*H) ≤ (s:ℝ) + Real.logb 2 D + 1/(A:ℝ)^201 ∧
      7 + 600 * Real.logb 2 A ≤ (s:ℝ) - Real.logb 2 a' - 2 * Real.logb 2 H ∧
      (ρ:ℝ) / ((a':ℝ)*r'*H) ≤ ((A:ℝ)^500)⁻¹) ∧
    ∀ {K : Type} [Field K] [NumberField K] {L₀ V : Type} [Field L₀] [Algebra L₀ K] [Algebra L₀ ℂ] {size : ℕ}
    (places : Finset (Ideal (𝓞 K)))
    (grid : Ideal (𝓞 K) → V → Fin size → ℤ)
    (reps : Ideal (𝓞 K) → (V → Fin size) → Finset (K →ₐ[L₀] ℂ))
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (raw : Ξ × (Fin j × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (w : ↥(allSelections (Fin j) (β × Fin d)) → P₁ ⊕ (Fin j → β) → MvPolynomial V K)
    (χ : Fin j × β → G → G →* Kˣ) (ζ : K) (Q : Fin j × β → G → Fin d → ZMod N)
    (π : Ideal (𝓞 K) → G ≃* G),
    (∀ v₀ ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L₀] ℂ), φ ∈ reps v₀ node →
      ∃ (Sg : AddSubgroup ((Fin j → Fin d) → ZMod N)) (B L : Fin j → Matrix (Fin d) (Fin d) ℂ)
        (direction : (Fin j → Fin d) → ℂ)
        (space : Submodule ℚ ((Fin j → Fin d) → ℚ)),
      (∀ g, ‖direction g‖ ≤ (M:ℝ)^e) ∧
      (∀ t, L t * B t = 1) ∧ (∀ t i j, ‖B t i j‖ ≤ (M:ℝ)^e) ∧
      (∀ t i j, ‖L t i j‖ ≤ (M:ℝ)^e) ∧
      Metric.infDist (WithLp.toLp 2 (globalFullTransform B direction) :
        EuclideanSpace ℂ (Fin j → Fin d)) (complexSpace space : Set _) ≤
          (2:ℝ)^(-precision a₀ M (deg i)*R^power') ∧
      LocalizeRaw (Equiv.refl _) Sg P₀ φ.toRingHom
        (fun p => (raw p).map (eval (fun i => (grid v₀ i (node i) : K))))
        letter (fun l => boundedLetter M l.2) B direction
        (fun a b => eval (fun i => (grid v₀ i (node i) : K)) (w a b))
        (fun a i => (χ a i).comp (π v₀).symm.toMonoidHom) ζ Q
        ⌈precision a₀ M (deg i)*R^widthExp⌉₊ ((2:ℝ)^(precision a₀ M (deg i)*R^massExp))
        ((2:ℝ)^(precision a₀ M (deg i)*R^origExp)) ((2:ℝ)^(-precision a₀ M (deg i)*R^finalExp))
        (rankConst*R^(-30:ℝ)) ∧
      Sg.index = M ∧
      satisfies Sg (deg i) η space) →
    ∀ (perm : Ideal (𝓞 K) → Equiv.Perm (JetIndex d J₀ × G))
      (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
      (maskCorr : Matrix X X K)
      (U₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
      (lift : Ideal (𝓞 K) → BoundedAlphabet ((Fin s × Bool) × (Fin j × β)) j M →
        Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
      (bad : ↥places → ℕ)
      (hπ : ∀ v ∈ places, ∀ j b, perm v (j,b) = (j,π v b))
      (hl : ∀ v : ↥places, ∀ i, (lift v.val i).rank ≤
        bad v * Fintype.card (JetIndex d J₀) + (1-U₀).rank + (1-corr).rank)
      (hc : (1-corr).rank * ⌊R⌋₊^29 ≤ 2*cc*Fintype.card (JetIndex d J₀ × G))
      (hb : ∀ v, bad v * ⌊R⌋₊^29 ≤ Fintype.card G)
      (hU : ((1-U₀).rank:ℝ)*R^31 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(cc:ℝ)))
      (hm : ((1-maskCorr).rank:ℝ)*R^29 ≤ (Fintype.card X:ℝ)*(8*(cc:ℝ))),
    let r₁ := Fintype.card X / (8*A^500)
    let U := fun v i => waveShear (perm v) (raw i) * (waveShear (perm v) corr).map (MvPolynomial.C : K →+* MvPolynomial V K) + (boundedLift M lift v i).map (MvPolynomial.C : K →+* MvPolynomial V K)
    let P := movingMaskPolynomial P₀ full M J J₀ letter (movingBlocks P₀ full M J J₀ towerSign w χ ζ Q) maskCorr
    ∀ v₀ ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L₀] ℂ), φ ∈ reps v₀ node →
    OrbitFiber (m₂:=M) (fun l => (P (U v₀) l).map (eval (fun i => (grid v₀ i (node i) : K))))
      φ.toRingHom (fun t l => (t,l)) Y (Fin a) (Fin r) A r₁ x
      ((2:ℝ)^((M:ℝ)^(10:ℝ))) ((2:ℝ)^(precision a₀ M (deg i)*R^(3*(10*z)+1)))
      ((2:ℝ)^(precision a₀ M (deg i)*R^(2*(10*z+1)+1))) (tol+tol) := by
  filter_upwards [scaledCorrectedFiber scale η hη j d hj C z a₀ hz ha₀ heq hd e power hp power' hp'
    widthExp massExp origExp finalExp rankConst hw horig hmass hfinal cc,
    scaleShape scale η hη hj hd eqv, node_floor scale (show 0 < j by omega)] with i run sizeData floor
  intro M R A N x J b β k J₀ G nz nb nj S₀ hindex coord P₀ P₁ W₀ W full X total ℓ s Ξ Y V₀ tol
  intro H D T r a a' r' ρ
  obtain ⟨hx,hx₀,hr,hn,hrT,hT,hs,hcard,hsize,hscale,dims⟩ := sizeData S₀ hindex coord
  obtain ⟨hu,hsteps,hdim,hwidth,shape⟩ := shapeOfDimensions dims floor hs
  have hstep : s + 1 ≤ A := dims.2.2.2.2.1
  refine ⟨le_trans (by decide : 1 ≤ 40) hu, hn, hdim, hwidth, (Nat.le_succ s).trans hstep, ?_, ?_⟩
  · exact shapeCardFin (a := a) (r := r) (H := H) (s := s) (D := D) (A := A) shape
  · intro K _ _ L₀ V _ _ _ size places grid reps letter raw w χ ζ Q π models
    exact run (G := G) (s := s) (K := K) (L₀ := L₀) (V := V) (size := size)
      (total := total) (r := r) P₀ places grid reps letter coord raw w χ ζ Q π
      (⟨0,hsteps⟩,false) T hr rfl hn hrT hT hx hx₀ hs hcard hsize hscale models

#print axioms scaledShapeFiber
end Q484.ExtensionsFull




