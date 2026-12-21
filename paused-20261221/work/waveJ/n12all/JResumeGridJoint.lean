import JAllAvailable
import N13StoppingATG
namespace Q484.OneEquation
open Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000

open Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Smooth Q484.Corners Q484.Compression
def actualJointStoppingTarget (k : ℕ) {d₀ : ℕ} {θ : Type} [Fintype θ] [DecidableEq θ]
    (T : Matrix (Fin d₀) (Fin d₀) (MvPolynomial θ ℚ)) (h : Fin d₀ → ℂ)
    (e : Fin d₀)
    (p : ℕ)
    (K : Type) [Field K] [NumberField K]
    (ef power : ℕ) (K₁ C₁ u T₁ A₁ C₂ : ℝ) : Prop :=
    let d := d₀^k
    let b := 100*d*k
    let pool := fun r j => primeWindowSet (window b r j)
    let c₁ := ((2*(k+65):ℕ):ℝ)
    let z := max (10*c₁) (u+3)
    let E₁ := 2*(2*(z+1)+1)
    ∃ (den : ℕ) (L : Matrix (Fin d₀) (Fin d₀) (MvPolynomial θ ℤ)), 0 < den ∧
      (∀ x y, MvPolynomial.map (Int.castRingHom ℚ) (L x y) = den • T x y) ∧
    ∃ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop ∧
      (∀ᶠ r in atTop, Q484.General.DenseSelectedAt (fun _ => e) (fun x => ∏ j, h (x j)) (symmetryForms (Fin d₀) k) k p b d r (j r) (q r) (pool r (j r))) ∧
      PaperScale (fun r => sampledIndex (Q484.General.stageSystem (fun x => ∏ i, h (x i))
        (symmetryForms (Fin d₀) k) d (level b d) (cutoff b) r (j r)) (pool r (j r)) (q r))
        (fun r => degree b r (j r)) ∧
      ((fun r => Real.log ((2:ℝ)^Q484.Scales.count b r (j r))) =o[atTop]
        (fun r => Real.log (degree b r (j r) : ℝ))) ∧
    ∀ {E : ℕ → Type} [∀ r, Field (E r)] [∀ r, NumberField (E r)]
    [∀ r, Algebra K (E r)] [∀ r, IsScalarTower ℚ K (E r)]
    [∀ r, FiniteDimensional K (E r)] [∀ r, IsGalois K (E r)]
    [∀ r, Fintype (E r ≃ₐ[K] E r)],
    let P := fun r => pool r (j r)

    let F := fun r => Q484.General.stageSystem (fun x => ∏ i, h (x i)) (symmetryForms (Fin d₀) k) d (level b d) (cutoff b) r (j r)

    let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
    ∀ (B : ∀ r, ∀ p : ↥(P r), Submodule (ZMod p.val) ((Fin k → (Fin d₀)) → ZMod p.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (hcpl : ∀ r, ∀ p : ↥(P r), IsCompl (W r p) (B r p))
      (ρ : ∀ r, ∀ p : ↥(P r), (E r ≃ₐ[K] E r) →*
        (((Fin k → (Fin d₀)) → ZMod p.val) ≃ₗ[ZMod p.val] ((Fin k → (Fin d₀)) → ZMod p.val))),
      (∀ u : θ → ℤ, ∀ᶠ r in atTop, ∀ p : ↥(P r),
        ((L.map (eval u)).det : ZMod p.val) ≠ 0 →
        ∃ (g : (E r ≃ₐ[K] E r)) (M : Matrix (Fin d₀) (Fin d₀) (ZMod p.val)) (c : ZMod p.val),
          (L.map (eval u)).map (Int.castRingHom (ZMod p.val)) = c • M ∧
          ∀ v, ρ r p g v = (tensorMatrix k M).mulVec v) →
      (let m := fun r => sampledIndex (F r) (P r) (q r)
       let N := fun r => (m r)^k
       ∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r)
        (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ∃ g : (E r ≃ₐ[K] E r) → (Matrix (Fin d₀) (Fin d₀) (ZMod (N r)))ˣ,
          (∀ γ l v, residueMap (Fin k → Fin d₀) (hdv l)
            (Q484.Tensor.tensorRelabel k (g γ) v) =
              ρ r l γ (residueMap (Fin k → Fin d₀) (hdv l) v)) ∧
          let S := samplingSubgroup (fun _ => e) (P r) haux hdv
            (fun l => pulledGraph (hcpl r l) (z l))
          ShiftAt K (E r) k d₀ (m r) (degree b r (j r):ℝ) ef power E₁ K₁ C₁ (u+1) T₁ A₁ C₂ S g h ∨
          ShiftAt K (E r) k d₀ (m r) (degree b r (j r):ℝ) ef power E₁ K₁ C₁ (u+1) T₁ A₁ C₂ S (fun γ => g γ⁻¹) h) →
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧
      Tendsto (fun n => stageSize d (level b d (R n)) (j (R n))) atTop atTop ∧
      Tendsto (fun n => degree b (R n) (j (R n))) atTop atTop ∧
      ((fun n => Real.log ((2:ℝ)^Q484.Scales.count b (R n) (j (R n)))) =o[atTop]
        (fun n => Real.log (degree b (R n) (j (R n)) : ℝ))) ∧
      ∀ᶠ n in atTop,
        (let V := equationSpace ℚ (F (R n))
         0 < finrank ℤ (Q484.MovingCompare.lattice V) ∧
         ∃ t : ℕ, ∃ basis : Module.Basis (Fin t) ℤ (Q484.MovingCompare.lattice V),
           (∀ i y, |(basis i : (Fin k → Fin d₀) → ℤ) y| ≤
             (2:ℤ)^Q484.Scales.count b (R n) (j (R n))) ∧
           V = Submodule.span ℚ (Set.range fun i => fun y =>
             ((basis i : (Fin k → Fin d₀) → ℤ) y : ℚ))) ∧
        StoppedAt T h k p (stageSize d (level b d (R n)) (j (R n)))
        (degree b (R n) (j (R n))) (sampledIndex (F (R n)) (P (R n)) (q (R n))) (F (R n)) ∧
        Metric.infDist (WithLp.toLp 2 (fun x : Fin k → Fin d₀ => ∏ i, h (x i)) :
          EuclideanSpace ℂ (Fin k → Fin d₀))
          (complexSpace (equationSpace ℚ (F (R n))) : Set _) ≤
          ((2:ℝ)^((stageSize d (level b d (R n)) (j (R n)))^5))⁻¹

theorem jointEquationAndStopping : ∀ (k : ℕ) {d₀ : ℕ} {θ : Type} [Fintype θ] [DecidableEq θ]
    (T : Matrix (Fin d₀) (Fin d₀) (MvPolynomial θ ℚ)) (h : Fin d₀ → ℂ)
    (hT : T.det ≠ 0) (e : Fin d₀)
    {p : ℕ}
    (he : h e ≠ 0)
    (hprime : p.Prime)
    {K : Type} [Field K] [NumberField K]
    {ι F₀ L₀ : Type} [Field F₀] [NumberField F₀] [Algebra F₀ ℂ] [Field L₀] [Fintype ι] [DecidableEq ι]
    (K₀ : Matrix (Fin d₀) (Fin d₀) (MvPolynomial ι F₀))
    (e₀ : Fin d₀ → F₀) (D : Matrix (Fin d₀) (Fin d₀) ℂ)
    (C : ℝ) (s : ℕ)
    (orbit : ∀ z, ∃ u : θ → ℂ, direction K₀ e₀ (algebraMap F₀ ℂ) D z =
      (T.map (eval₂Hom (Rat.castHom ℂ) u)).mulVec h ∧ ‖u‖ ≤ C*(1+‖z‖)^s)
    (f : MvPolynomial ι F₀) (hf : f ≠ 0) (c : (Fin k → Fin d₀) → ℚ)
    (β : ℂ) (hb' : β ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ c (polynomialSample k K₀ e₀ (algebraMap F₀ ℂ) D z) =
      β * eval₂Hom (algebraMap F₀ ℂ) z f)
    (v₁ v₂ : ι → ℂ) (hi : LinearIndependent ℂ ![direction K₀ e₀ (algebraMap F₀ ℂ) D v₁, direction K₀ e₀ (algebraMap F₀ ℂ) D v₂])
    (τ : F₀ →+* L₀) (Γ : ι → L₀) (hdet : (K₀.map (eval₂Hom τ Γ)).det = 1)
    (imag : F₀) (himag : imag^2 = -1) (hk : 2 ≤ k)
    (ef : ℕ) (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (flat : atgComplexFlat25)
    (power : ℕ) (K₁ C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (u T₁ A₁ C₂ : ℝ) (hT₁ : 49 ≤ T₁) (hu : 45 ≤ u)
    (supply :
    let d := d₀^k
    let b := 100*d*k
    let pool := fun r j => primeWindowSet (window b r j)
    let c₁ := ((2*(k+65):ℕ):ℝ)
    let z := max (10*c₁) (u+3)
    let E₁ := 2*(2*(z+1)+1)
    ∀ (den : ℕ) (L : Matrix (Fin d₀) (Fin d₀) (MvPolynomial θ ℤ)), 0 < den →
      (∀ x y, MvPolynomial.map (Int.castRingHom ℚ) (L x y) = den • T x y) →
    ∀ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop →
      Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop →
      (∀ᶠ r in atTop, Q484.General.DenseSelectedAt (fun _ => e) (fun x => ∏ j, h (x j)) (symmetryForms (Fin d₀) k) k p b d r (j r) (q r) (pool r (j r))) →
      PaperScale (fun r => sampledIndex (Q484.General.stageSystem (fun x => ∏ i, h (x i))
        (symmetryForms (Fin d₀) k) d (level b d) (cutoff b) r (j r)) (pool r (j r)) (q r))
        (fun r => degree b r (j r)) →
      ((fun r => Real.log ((2:ℝ)^Q484.Scales.count b r (j r))) =o[atTop]
        (fun r => Real.log (degree b r (j r) : ℝ))) →
    let P := fun r => pool r (j r)
    let F := fun r => Q484.General.stageSystem (fun x => ∏ i, h (x i)) (symmetryForms (Fin d₀) k) d (level b d) (cutoff b) r (j r)
    let m := fun r => sampledIndex (F r) (P r) (q r)
    (∀ A : (Fin k → Fin d₀) → MvPolynomial ι F₀,
      (fun w => eval₂Hom τ Γ (A w)) = pureCoordinates k (τ ∘ e₀) →
      ∃ (den₂ ef₂ : ℕ) (ηWeight u₂ T₂ A₂ C₃ z₂ : ℝ),
      0 < den₂ ∧ 0 ≤ ηWeight ∧ 45 ≤ u₂ ∧ 49 ≤ T₂ ∧ u₂+3 ≤ z₂ ∧ 10*c₁ ≤ z₂ ∧
      ∀ accuracy : ℝ, 0 < accuracy →
      ∃ (power₂ : ℕ) (E₀ K₂ C₀ b₀ cGrid : ℝ) (bound : ℕ),
      2*(2*(z₂+1)+1) ≤ E₀ ∧ 0 ≤ C₀ ∧ b₀+2 ≤ cGrid ∧
      ∀ᶠ r in atTop, ¬ p ∣ m r →
        ∀ S : AddSubgroup ((Fin k → Fin d₀) → ZMod ((m r)^k)), S.index = m r →
          (∀ [NeZero ((m r)^k)] [Fintype S],
            sampledBounds (fun x => ∏ i, h (x i)) (m r) k ((m r)^k) S) →
          GridSupply F₀ imag m (fun r => (Q484.Scales.degree b r (j r):ℝ)) k d₀ p ef₂
            power₂ E₀ z₂ K₂ C₀ ηWeight accuracy b₀ cGrid k den₂ u₂ T₂ A₂ C₃ r
            S K₀ D A bound) ∧
    ∀ result : Prop, (
    ∀ {E : ℕ → Type} [∀ r, Field (E r)] [∀ r, NumberField (E r)]
    [∀ r, Algebra K (E r)] [∀ r, IsScalarTower ℚ K (E r)]
    [∀ r, FiniteDimensional K (E r)] [∀ r, IsGalois K (E r)]
    [∀ r, Fintype (E r ≃ₐ[K] E r)],
    let P := fun r => pool r (j r)

    let F := fun r => Q484.General.stageSystem (fun x => ∏ i, h (x i)) (symmetryForms (Fin d₀) k) d (level b d) (cutoff b) r (j r)

    let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
    ∀ (B : ∀ r, ∀ p : ↥(P r), Submodule (ZMod p.val) ((Fin k → (Fin d₀)) → ZMod p.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (hcpl : ∀ r, ∀ p : ↥(P r), IsCompl (W r p) (B r p))
      (ρ : ∀ r, ∀ p : ↥(P r), (E r ≃ₐ[K] E r) →*
        (((Fin k → (Fin d₀)) → ZMod p.val) ≃ₗ[ZMod p.val] ((Fin k → (Fin d₀)) → ZMod p.val))),
      (∀ u : θ → ℤ, ∀ᶠ r in atTop, ∀ p : ↥(P r),
        ((L.map (eval u)).det : ZMod p.val) ≠ 0 →
        ∃ (g : (E r ≃ₐ[K] E r)) (M : Matrix (Fin d₀) (Fin d₀) (ZMod p.val)) (c : ZMod p.val),
          (L.map (eval u)).map (Int.castRingHom (ZMod p.val)) = c • M ∧
          ∀ v, ρ r p g v = (tensorMatrix k M).mulVec v) →
      (let m := fun r => sampledIndex (F r) (P r) (q r)
       let N := fun r => (m r)^k
       ∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r)
        (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ∃ g : (E r ≃ₐ[K] E r) → (Matrix (Fin d₀) (Fin d₀) (ZMod (N r)))ˣ,
          (∀ γ l v, residueMap (Fin k → Fin d₀) (hdv l)
            (Q484.Tensor.tensorRelabel k (g γ) v) =
              ρ r l γ (residueMap (Fin k → Fin d₀) (hdv l) v)) ∧
          let S := samplingSubgroup (fun _ => e) (P r) haux hdv
            (fun l => pulledGraph (hcpl r l) (z l))
          ShiftAt K (E r) k d₀ (m r) (degree b r (j r):ℝ) ef power E₁ K₁ C₁ (u+1) T₁ A₁ C₂ S g h ∨
          ShiftAt K (E r) k d₀ (m r) (degree b r (j r):ℝ) ef power E₁ K₁ C₁ (u+1) T₁ A₁ C₂ S (fun γ => g γ⁻¹) h) →
      result) → result),
    eval₂Hom τ Γ f ≠ 0 ∧
    actualJointStoppingTarget k T h e p K ef power K₁ C₁ u T₁ A₁ C₂ := by
  intro k d₀ θ _ _ T h hT e p he hprime K _ _ ι F₀ L₀ _ _ _ _ _ _ K₀ e₀ D C s orbit
    f hf c β hb' read v₁ v₂ hi τ Γ hdet imag himag hk ef extension comparison boundary flat
    power K₁ C₁ hC₁ u T₁ A₁ C₂ hT₁ hu supply
  obtain ⟨flux, seed⟩ := Q484.Spectral.inputsFromATG25 extension comparison boundary flat
  constructor
  · exact one_equation_all_primes_from_joint_supply (K := K) k T h hT e he hprime
      K₀ e₀ D C s orbit f hf c β hb' read v₁ v₂ hi τ Γ hdet imag himag hk ef flux seed
      power K₁ C₁ hC₁ u T₁ A₁ C₂ hT₁ hu supply
  · exact height_stopping_all_primes (K := K) k T h hT e he hprime hk ef flux seed
      power K₁ C₁ hC₁ u T₁ A₁ C₂ hT₁ hu
end Q484.OneEquation
#print axioms Q484.OneEquation.jointEquationAndStopping
