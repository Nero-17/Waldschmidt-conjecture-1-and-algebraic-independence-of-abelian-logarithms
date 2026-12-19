import Q484.OneEquation.GraphEither
import Q484.OneEquation.PolyShiftExclusion
import Q484.OneEquation.OrdinaryTargets
import Q484.OneEquation.GridSupply
namespace Q484.OneEquation
open Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000

open Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Smooth Q484.Corners Q484.Compression
theorem one_equation_finite (k : ℕ) {d₀ : ℕ} {I : Type} [Fintype I] (θ : I → Type) [∀ i, Fintype (θ i)] [∀ i, DecidableEq (θ i)]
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
    {ι F₀ L₀ : Type} [Field F₀] [NumberField F₀] [Algebra F₀ ℂ] [Field L₀] [Fintype ι] [DecidableEq ι]
    (K₀ : Matrix (Fin d₀) (Fin d₀) (MvPolynomial ι F₀))
    (e₀ : Fin d₀ → F₀) (D : Matrix (Fin d₀) (Fin d₀) ℂ)
    (C : I → ℝ) (s : I → ℕ)
    (orbit : ∀ i z, ∃ u : θ i → ℂ, direction K₀ e₀ (algebraMap F₀ ℂ) D z =
      ((T i).map (eval₂Hom (Rat.castHom ℂ) u)).mulVec h ∧ ‖u‖ ≤ C i*(1+‖z‖)^(s i))
    (f : MvPolynomial ι F₀) (hf : f ≠ 0) (c : (Fin (k+1) → Fin d₀) → ℚ)
    (β : ℂ) (hb' : β ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ c (polynomialSample (k+1) K₀ e₀ (algebraMap F₀ ℂ) D z) =
      β * eval₂Hom (algebraMap F₀ ℂ) z f)
    (v₁ v₂ : ι → ℂ) (hi : LinearIndependent ℂ ![direction K₀ e₀ (algebraMap F₀ ℂ) D v₁, direction K₀ e₀ (algebraMap F₀ ℂ) D v₂])
    (τ : F₀ →+* L₀) (Γ : ι → L₀) (hdet : (K₀.map (eval₂Hom τ Γ)).det = 1)
    (imag : F₀) (himag : imag^2 = -1) (hk : 2 ≤ k+1)
    (ef : ℕ) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (power : ℕ) (K₁ C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (u T₁ A₁ C₂ : ℝ) (hT₁ : 49 ≤ T₁) (hu : 45 ≤ u)
    (available :
    let c₁ := ((2*(k+1+65):ℕ):ℝ)
    let z := max (10*c₁) (u+3)
    let E₁ := 2*(2*(z+1)+1)
    ∀ (den : I → ℕ) (L : ∀ i, Matrix (Fin d₀) (Fin d₀) (MvPolynomial (θ i) ℤ)),
      (∀ i, 0 < den i) →
      (∀ i x y, MvPolynomial.map (Int.castRingHom ℚ) (L i x y) = den i • T i x y) →
    ∀ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop →
      Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop →
      (∀ᶠ r in atTop, Q484.General.DenseSelectedAt (fun _ => e) (fun x => ∏ j, h (x j)) (symmetryForms (Fin d₀) (k+1)) (k+1) p b d r (j r) (q r) (pool r (j r))) →
      PaperScale (fun r => sampledIndex (Q484.General.stageSystem (fun x => ∏ i, h (x i))
        (symmetryForms (Fin d₀) (k+1)) d (level b d) (cutoff b) r (j r)) (pool r (j r)) (q r))
        (fun r => degree b r (j r)) →
      ((fun r => Real.log ((2:ℝ)^Q484.Scales.count b r (j r))) =o[atTop]
        (fun r => Real.log (degree b r (j r) : ℝ))) →
    ∀ result : Prop, (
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
    let m := fun r => sampledIndex (F r) (P r) (q r)
    (∀ A : (Fin (k+1) → Fin d₀) → MvPolynomial ι F₀,
      (fun w => eval₂Hom τ Γ (A w)) = pureCoordinates (k+1) (τ ∘ e₀) →
      ∃ (den₂ ef₂ : ℕ) (ηWeight u₂ T₂ A₂ C₃ z₂ : ℝ),
      0 < den₂ ∧ 0 ≤ ηWeight ∧ 45 ≤ u₂ ∧ 49 ≤ T₂ ∧ u₂+3 ≤ z₂ ∧ 10*c₁ ≤ z₂ ∧
      ∀ accuracy : ℝ, 0 < accuracy →
      ∃ (power₂ : ℕ) (E₀ K₂ C₀ b₀ cGrid : ℝ) (bound : ℕ),
      2*(2*(z₂+1)+1) ≤ E₀ ∧ 0 ≤ C₀ ∧ b₀+2 ≤ cGrid ∧
      ∀ᶠ r in atTop, ¬ p ∣ m r →
        ∀ S : AddSubgroup ((Fin (k+1) → Fin d₀) → ZMod ((m r)^(k+1))), S.index = m r →
          (∀ [NeZero ((m r)^(k+1))] [Fintype S],
            sampledBounds (fun x => ∏ i, h (x i)) (m r) (k+1) ((m r)^(k+1)) S) →
          GridSupply F₀ imag m (fun r => (Q484.Scales.degree b r (j r):ℝ)) (k+1) d₀ p ef₂
            power₂ E₀ z₂ K₂ C₀ ηWeight accuracy b₀ cGrid (k+1) den₂ u₂ T₂ A₂ C₃ r
            S K₀ D A bound) → result) → result) :
    eval₂Hom τ Γ f ≠ 0 := by
  intro zero
  letI : Fact p.Prime := ⟨hprime⟩
  let c₁ := ((2*(k+1+65):ℕ):ℝ)
  let z := max (10*c₁) (u+3)
  let E₁ := 2*(2*(z+1)+1)
  have huz : u+3 ≤ z := le_max_right _ _
  have hzc : 10*c₁ ≤ z := le_max_left _ _
  obtain ⟨den,L,hden,hL,j,q,hN,hD,sel,scale,small,run⟩ :=
    stopping_moving k θ T chooseAt h hT e hd he hprime pool hδ hδ1 hp hbdef (Module.finrank ℚ K : ℝ)
  apply available den L hden hL j q hN hD sel scale small False
  intro E _ _ _ _ _ _ _ P choice F W B _ hcpl ρ action shifts m supply
  have count := graph_moving_either (K := K) (E := E) (P := P) (j := j) (q := q) sel scale hk ef z
    (by linarith) ordinaryTargets (ordinary_data seed) (fun _ ht => ht.2) flux seed
    power E₁ c₁ K₁ C₁ le_rfl le_rfl hzc hC₁ (u+1) T₁ A₁ C₂ hT₁ (by linarith) (by linarith)
    B hcpl ρ shifts
  obtain ⟨i,R,ht,_,hs⟩ := run (G := fun r => E r ≃ₐ[K] E r) B hcpl ρ action (by
    filter_upwards [count] with r hr
    intro inst haux hdv z
    obtain ⟨g,hg,hcount⟩ := hr haux hdv z
    refine ⟨g,hg,?_⟩
    rw [Q484.Quant.orbit_degree K (E r)] at hcount
    exact hcount)
  have card : d = d₀^(k+1) := by simpa using hd
  have pos : 0 < d₀ := Fin.pos e
  have hb : 0 < b := by rw [hbdef]; positivity
  obtain ⟨A,hA,test⟩ := selected_witness k K₀ e₀ (algebraMap F₀ ℂ) D (T i) (hT i) h (C i) (s i)
    (orbit i) f hf c β hb' read v₁ v₂ hi card hb hN sel scale ht (hs.mono fun _ hr => hr.1) τ Γ hdet zero
  obtain ⟨den₂,ef₂,ηWeight,u₂,T₂,A₂,C₃,z₂,hd₂,hη,hu₂,hT₂,huz₂,hzc₂,grids⟩ := supply A hA
  obtain ⟨accuracy,hpos,applyGrid⟩ := poly_sampled_exclusion F₀ imag himag scale hk (Fin.pos e)
    p ef₂ z₂ (by linarith) ordinaryTargets (ordinary_data seed) (fun _ ht => ht.2) flux seed
    ηWeight hη den₂ hd₂ u₂ T₂ A₂ C₃ hT₂ hu₂ huz₂
  obtain ⟨power₂,E₀,K₂,C₀,b₀,cGrid,bound,hE,hC,hgrid,ready⟩ := grids accuracy hpos
  have excludedOften := applyGrid power₂ E₀ c₁ K₂ C₀ hE le_rfl hzc₂ hC
    ι K₀ D A h b₀ cGrid hgrid bound (test bound)
  obtain ⟨r,⟨hpp,S,idx,cond,excluded⟩,yes⟩ := (excludedOften.and_eventually ready).exists
  exact GridSupply.exclude F₀ imag m (fun r => (Q484.Scales.degree b r (j r):ℝ))
    (k+1) d₀ p ef₂ power₂ E₀ z₂ K₂ C₀ ηWeight accuracy b₀ cGrid (k+1) den₂ u₂ T₂ A₂ C₃ r
    S K₀ D A bound (yes hpp S idx @cond) @excluded

#print axioms one_equation_finite
end Q484.OneEquation
