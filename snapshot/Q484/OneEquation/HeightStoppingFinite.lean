import Q484.OneEquation.ShiftStopping
namespace Q484.OneEquation
open Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

open Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Smooth Q484.Corners Q484.Compression
theorem height_stopping_finite (k : ℕ) {d₀ : ℕ} {I : Type} [Fintype I] (θ : I → Type) [∀ i, Fintype (θ i)] [∀ i, DecidableEq (θ i)]
    (T : ∀ i, Matrix (Fin d₀) (Fin d₀) (MvPolynomial (θ i) ℚ)) (chooseAt : ℕ → ℕ → I) (h : (Fin d₀) → ℂ)
    (hT : ∀ i, (T i).det ≠ 0) (e : (Fin d₀))
    {p b d : ℕ} (hd : d = Fintype.card (Fin (k+1) → (Fin d₀)))
    (he : h e ≠ 0)
    (hprime : p.Prime)
    (pool : ℕ → ℕ → Finset ℕ) [∀ r j, ∀ p : ↥(pool r j), Fact p.val.Prime]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, ∀ j < d, pool r j ⊆ primeWindowSet (window b r j) ∧
      δ * ((primeWindowSet (window b r j)).card : ℝ) ≤ ((pool r j).card : ℝ))
    (hbdef : b = 100 * d₀^(k+1) * (k+1)) {K : Type} [Field K] [NumberField K]
    (hk : 2 ≤ k+1) (ef : ℕ)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (power : ℕ) (K₁ C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (u T₁ A₁ C₂ : ℝ) (hT₁ : 49 ≤ T₁) (hu : 45 ≤ u) :
    let c₁ := ((2*(k+1+65):ℕ):ℝ)
    let z := max (10*c₁) (u+3)
    let E₁ := 2*(2*(z+1)+1)
    ∃ (den : I → ℕ) (L : ∀ i, Matrix (Fin d₀) (Fin d₀) (MvPolynomial (θ i) ℤ)),
      (∀ i, 0 < den i) ∧
      (∀ i x y, MvPolynomial.map (Int.castRingHom ℚ) (L i x y) = den i • T i x y) ∧
    ∃ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop ∧
      (∀ᶠ r in atTop, Q484.General.DenseSelectedAt (fun _ => e) (fun x => ∏ j, h (x j)) (symmetryForms (Fin d₀) (k+1)) (k+1) p b d r (j r) (q r) (pool r (j r))) ∧
      PaperScale (fun r => sampledIndex (Q484.General.stageSystem (fun x => ∏ i, h (x i))
        (symmetryForms (Fin d₀) (k+1)) d (level b d) (cutoff b) r (j r)) (pool r (j r)) (q r))
        (fun r => degree b r (j r)) ∧
      ((fun r => Real.log ((2:ℝ)^Q484.Scales.count b r (j r))) =o[atTop]
        (fun r => Real.log (degree b r (j r) : ℝ))) ∧
    ∀ {E : ℕ → Type} [∀ r, Field (E r)] [∀ r, NumberField (E r)]
    [∀ r, Algebra K (E r)] [∀ r, IsScalarTower ℚ K (E r)]
    [∀ r, FiniteDimensional K (E r)] [∀ r, IsGalois K (E r)]
    [∀ r, Fintype (E r ≃ₐ[K] E r)],
    let P := fun r => pool r (j r)
    let choice := fun r => chooseAt r (j r)

    let F := fun r => Q484.General.stageSystem (fun x => ∏ i, h (x i)) (symmetryForms (Fin d₀) (k+1)) d (level b d) (cutoff b) r (j r)

    let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
    ∀ (B : ∀ r, ∀ p : ↥(P r), Submodule (ZMod p.val) ((Fin (k+1) → (Fin d₀)) → ZMod p.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (hcpl : ∀ r, ∀ p : ↥(P r), IsCompl (W r p) (B r p))
      (ρ : ∀ r, ∀ p : ↥(P r), (E r ≃ₐ[K] E r) →*
        (((Fin (k+1) → (Fin d₀)) → ZMod p.val) ≃ₗ[ZMod p.val] ((Fin (k+1) → (Fin d₀)) → ZMod p.val))),
      (∀ i, ∀ u : θ i → ℤ, ∀ᶠ r in atTop, choice r = i → ∀ p : ↥(P r),
        (((L i).map (eval u)).det : ZMod p.val) ≠ 0 →
        ∃ (g : (E r ≃ₐ[K] E r)) (M : Matrix (Fin d₀) (Fin d₀) (ZMod p.val)) (c : ZMod p.val),
          ((L i).map (eval u)).map (Int.castRingHom (ZMod p.val)) = c • M ∧
          ∀ v, ρ r p g v = (tensorMatrix (k+1) M).mulVec v) →
      (let m := fun r => sampledIndex (F r) (P r) (q r)
       let N := fun r => (m r)^(k+1)
       ∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r)
        (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ∃ g : (E r ≃ₐ[K] E r) → (Matrix (Fin d₀) (Fin d₀) (ZMod (N r)))ˣ,
          (∀ γ l v, residueMap (Fin (k+1) → Fin d₀) (hdv l)
            (Q484.Tensor.tensorRelabel (k+1) (g γ) v) =
              ρ r l γ (residueMap (Fin (k+1) → Fin d₀) (hdv l) v)) ∧
          let S := samplingSubgroup (fun _ => e) (P r) haux hdv
            (fun l => pulledGraph (hcpl r l) (z l))
          ShiftAt K (E r) (k+1) d₀ (m r) (degree b r (j r):ℝ) ef power E₁ K₁ C₁ (u+1) T₁ A₁ C₂ S g h ∨
          ShiftAt K (E r) (k+1) d₀ (m r) (degree b r (j r):ℝ) ef power E₁ K₁ C₁ (u+1) T₁ A₁ C₂ S (fun γ => g γ⁻¹) h) →
    ∃ (i : I) (R : ℕ → ℕ), Tendsto R atTop atTop ∧ (∀ n, choice (R n) = i) ∧
      Tendsto (fun n => stageSize d (level b d (R n)) (j (R n))) atTop atTop ∧
      Tendsto (fun n => degree b (R n) (j (R n))) atTop atTop ∧
      ((fun n => Real.log ((2:ℝ)^Q484.Scales.count b (R n) (j (R n)))) =o[atTop]
        (fun n => Real.log (degree b (R n) (j (R n)) : ℝ))) ∧
      ∀ᶠ n in atTop,
        (let V := equationSpace ℚ (F (R n))
         0 < finrank ℤ (Q484.MovingCompare.lattice V) ∧
         ∃ t : ℕ, ∃ basis : Module.Basis (Fin t) ℤ (Q484.MovingCompare.lattice V),
           (∀ i y, |(basis i : (Fin (k+1) → Fin d₀) → ℤ) y| ≤
             (2:ℤ)^Q484.Scales.count b (R n) (j (R n))) ∧
           V = Submodule.span ℚ (Set.range fun i => fun y =>
             ((basis i : (Fin (k+1) → Fin d₀) → ℤ) y : ℚ))) ∧
        StoppedAt (T i) h (k+1) p (stageSize d (level b d (R n)) (j (R n)))
        (degree b (R n) (j (R n))) (sampledIndex (F (R n)) (P (R n)) (q (R n))) (F (R n)) ∧
        Metric.infDist (WithLp.toLp 2 (fun x : Fin (k+1) → Fin d₀ => ∏ i, h (x i)) :
          EuclideanSpace ℂ (Fin (k+1) → Fin d₀))
          (complexSpace (equationSpace ℚ (F (R n))) : Set _) ≤
          ((2:ℝ)^((stageSize d (level b d (R n)) (j (R n)))^5))⁻¹ := by
  intro c₁ z E₁
  obtain ⟨den,L,hden,hL,j,q,hN,hD,sel,scale,small,run⟩ :=
    stopping_moving k θ T chooseAt h hT e hd he hprime pool hδ hδ1 hp hbdef (Module.finrank ℚ K : ℝ)
  refine ⟨den,L,hden,hL,j,q,hN,hD,sel,scale,small,?_⟩
  intro E _ _ _ _ _ _ _ P choice F W B _ hcpl ρ action shifts
  have huz : u+3 ≤ z := le_max_right _ _
  have hzc : 10*c₁ ≤ z := le_max_left _ _
  have count := graph_moving_either (K := K) (E := E) (P := P) (j := j) (q := q) sel scale hk ef z
    (by linarith) ordinaryTargets (ordinary_data seed) (fun _ ht => ht.2) flux seed
    power E₁ c₁ K₁ C₁ le_rfl le_rfl hzc hC₁ (u+1) T₁ A₁ C₂ hT₁ (by linarith) (by linarith)
    B hcpl ρ shifts
  obtain ⟨i,R,ht,hchoice,stopped⟩ := run (G := fun r => E r ≃ₐ[K] E r) B hcpl ρ action (by
    filter_upwards [count] with r hr
    intro inst haux hdv z
    obtain ⟨g,hg,hcount⟩ := hr haux hdv z
    refine ⟨g,hg,?_⟩
    rw [Q484.Quant.orbit_degree K (E r)] at hcount
    exact hcount)
  refine ⟨i,R,ht,hchoice,hN.comp ht,hD.comp ht,small.comp_tendsto ht,?_⟩
  filter_upwards [ht.eventually sel,stopped] with n selected doneAt
  refine ⟨?_,doneAt⟩
  dsimp only
  rw [lattice_equationSpace]
  exact ⟨selected.basis.1,selected.basis.2.2⟩

#print axioms height_stopping_finite
end Q484.OneEquation
