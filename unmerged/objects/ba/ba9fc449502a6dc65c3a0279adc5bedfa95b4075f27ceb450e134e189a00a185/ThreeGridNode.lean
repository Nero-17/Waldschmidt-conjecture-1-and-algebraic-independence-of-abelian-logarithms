import Q484.OneEquation.NodeGrid
import Q484.CompareFull.ReceiveGrid
import Q484.MixedSlots.ThreeGridRetain
import Q484.MixedSlots.ExactGaloisWitness
import Q484.MixedSlots.GraphEither
import Q484.MixedSlots.GridSampled
import Q484.OneEquation.GraphEither
import Q484.OneEquation.PolyShiftExclusion
import Q484.OneEquation.OrdinaryTargets
import Q484.OneEquation.GridSupply
namespace Q484.MixedSlots
open Q484.OneEquation
open Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000

open Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Smooth Q484.Corners Q484.Compression
theorem threeGridNode (k : ℕ) {d₀ : ℕ} {θ : Type} [Fintype θ] [DecidableEq θ]
    (T : Matrix (Fin d₀) (Fin d₀) (MvPolynomial θ ℚ)) (h : (Fin (k+1) → Fin d₀) → ℂ)
    (hT : T.det ≠ 0) (e : Fin (k+1) → Fin d₀)
    (initial : Set ((Fin (k+1) → Fin d₀) → ℤ))
    (hbound : ∀ f ∈ initial, ∀ i, (f i).natAbs ≤ 1)
    (hz : ∀ f ∈ initial, integralForm ℂ f h = 0)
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
    (e₀ : (Fin (k+1) → Fin d₀) → F₀) (D : Matrix (Fin d₀) (Fin d₀) ℂ)
    (f : MvPolynomial ι F₀) (hf : f ≠ 0) (c : (Fin (k+1) → Fin d₀) → ℚ)
    (β : ℂ) (hb' : β ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ c (slotPolynomialSample (k+1) K₀ e₀ (algebraMap F₀ ℂ) D z) =
      β * eval₂Hom (algebraMap F₀ ℂ) z f)
    (v₁ v₂ : ι → ℂ) (hi : LinearIndependent ℂ ![slotPolynomialSample (k+1) K₀ e₀ (algebraMap F₀ ℂ) D v₁, slotPolynomialSample (k+1) K₀ e₀ (algebraMap F₀ ℂ) D v₂])
    (span : ∀ (j q : ℕ → ℕ),
      Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop →
      (∀ᶠ r in atTop, DenseSelectedAt e h initial (k+1) p b d r (j r) (q r) (pool r (j r))) →
      ∀ R : ℕ → ℕ, Tendsto R atTop atTop →
      let H := fun r => Q484.General.stageSystem h initial d (level b d) (cutoff b) (R r) (j (R r))
      (∀ᶠ r in atTop, SlotStoppedAt (k+1) T h p (stageSize d (level b d (R r)) (j (R r)))
        (degree b (R r) (j (R r))) (sampledIndex (H r) (pool (R r) (j (R r))) (q (R r))) initial (H r)) →
      ∀ᶠ r in atTop, ∀ z, slotPolynomialSample (k+1) K₀ e₀ (algebraMap F₀ ℂ) D z ∈ equationSpace ℂ (H r))
    (τ : F₀ →+* L₀) (Γ : ι → L₀) (hdet : (K₀.map (eval₂Hom τ Γ)).det = 1)
    (imag : F₀) (himag : imag^2 = -1) (hk : 2 ≤ k+1)
    (ef : ℕ) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (power : ℕ) (K₁ C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (u T₁ A₁ C₂ : ℝ) (hT₁ : 49 ≤ T₁) (hu : 45 ≤ u)
    (hDdet : D.det ≠ 0)
    (hnode : ∀ z : ι → ℂ, (K₀.map (eval₂Hom (algebraMap F₀ ℂ) z)).det = 1)
    (v₀ : Ideal (𝓞 F₀)) [v₀.IsMaximal]
    [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (available :
    letI : Fact p.Prime := ⟨hprime⟩
    let c₁ := ((2*(k+1+65):ℕ):ℝ)
    let z := max (10*c₁) (u+3)
    let E₁ := 2*(2*(z+1)+1)
    ∀ (den : ℕ) (L : Matrix (Fin d₀) (Fin d₀) (MvPolynomial θ ℤ)), 0 < den →
      (∀ x y, MvPolynomial.map (Int.castRingHom ℚ) (L x y) = den • T x y) →
    ∀ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop →
      Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop →
      (∀ᶠ r in atTop, Q484.General.DenseSelectedAt e h initial (k+1) p b d r (j r) (q r) (pool r (j r))) →
      PaperScale (fun r => sampledIndex (Q484.General.stageSystem h
        initial d (level b d) (cutoff b) r (j r)) (pool r (j r)) (q r))
        (fun r => degree b r (j r)) →
      ((fun r => Real.log ((2:ℝ)^Q484.Scales.count b r (j r))) =o[atTop]
        (fun r => Real.log (degree b r (j r) : ℝ))) →
    ∀ result : Prop, (
    ∀ {E : ℕ → Type} [∀ r, Field (E r)] [∀ r, NumberField (E r)]
    [∀ r, Algebra K (E r)] [∀ r, IsScalarTower ℚ K (E r)]
    [∀ r, FiniteDimensional K (E r)] [∀ r, IsGalois K (E r)]
    [∀ r, Fintype (E r ≃ₐ[K] E r)],
    let P := fun r => pool r (j r)

    let F := fun r => Q484.General.stageSystem h initial d (level b d) (cutoff b) r (j r)

    let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
    ∀ (B : ∀ r, ∀ p : ↥(P r), Submodule (ZMod p.val) ((Fin (k+1) → (Fin d₀)) → ZMod p.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (hcpl : ∀ r, ∀ p : ↥(P r), IsCompl (W r p) (B r p))
      (ρ : ∀ r, ∀ p : ↥(P r), (E r ≃ₐ[K] E r) →*
        (((Fin (k+1) → (Fin d₀)) → ZMod p.val) ≃ₗ[ZMod p.val] ((Fin (k+1) → (Fin d₀)) → ZMod p.val))),
      (∀ u : θ → ℤ, ∀ᶠ r in atTop, ∀ p : ↥(P r),
        ((L.map (eval u)).det : ZMod p.val) ≠ 0 →
        ∃ (g : (E r ≃ₐ[K] E r)) (M : Matrix (Fin d₀) (Fin d₀) (ZMod p.val)) (c : ZMod p.val),
          (L.map (eval u)).map (Int.castRingHom (ZMod p.val)) = c • M ∧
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
          let S := samplingSubgroup e (P r) haux hdv
            (fun l => pulledGraph (hcpl r l) (z l))
          SlotShiftAt K (E r) (k+1) d₀ (m r) (degree b r (j r):ℝ) ef power E₁ K₁ C₁ (u+1) T₁ A₁ C₂ S g h ∨
          SlotShiftAt K (E r) (k+1) d₀ (m r) (degree b r (j r):ℝ) ef power E₁ K₁ C₁ (u+1) T₁ A₁ C₂ S (fun γ => g γ⁻¹) h) →
    let m := fun r => sampledIndex (F r) (P r) (q r)
    (∀ A : (Fin (k+1) → Fin d₀) → MvPolynomial ι F₀,
      (fun w => eval₂Hom τ Γ (A w)) = (τ ∘ e₀) →
      (∀ (B : ℕ) (t : ℝ), ∃ᶠ r in atTop, ¬ p ∣ m r ∧
        ∃ S : AddSubgroup ((Fin (k+1) → Fin d₀) → ZMod ((m r)^(k+1))), S.index = m r ∧
          (∀ [NeZero ((m r)^(k+1))] [Fintype S],
            sampledBounds h (m r) (k+1) ((m r)^(k+1)) S) ∧
          GridTest (k+1) K₀ (algebraMap F₀ ℂ) D A (m r) (Q484.Scales.degree b r (j r)) B t S) →
      ∃ (ef₂ : ℕ) (ηWeight u₂ T₂ A₂ C₃ z₂ : ℝ),
      0 < ηWeight ∧ 45 ≤ u₂ ∧ 49 ≤ T₂ ∧ u₂+3 ≤ z₂ ∧ 10*c₁ ≤ z₂ ∧
      ∀ accuracy : ℝ, 0 < accuracy →
      ∃ (E₀ K₂ C₀ b₀ cGrid : ℝ),
      2*(2*(z₂+1)+1) ≤ E₀ ∧ 0 ≤ C₀ ∧ 43 ≤ b₀ ∧ b₀+5 ≤ z₂ ∧ b₀+2 ≤ cGrid ∧
      ∀ t : ℝ, ∃ᶠ r in atTop, ¬ p ∣ m r ∧
        ∃ S : AddSubgroup ((Fin (k+1) → Fin d₀) → ZMod ((m r)^(k+1))), S.index = m r ∧
          (∀ [NeZero ((m r)^(k+1))] [Fintype S],
            sampledBounds h (m r) (k+1) ((m r)^(k+1)) S) ∧
          GridTest (k+1) K₀ (algebraMap F₀ ℂ) D A (m r) (Q484.Scales.degree b r (j r)) 3 t S ∧
          ¬ NodeGrid F₀ m (fun r => Q484.Scales.degree b r (j r)) (k+1) d₀ p ef₂
            E₀ K₂ C₀ accuracy ι e₀ A b₀ cGrid (k+1) u₂ T₂ A₂ C₃ r
            K₀ D S τ Γ v₀) → result) → result) :
    eval₂Hom τ Γ f ≠ 0 := by
  intro zero
  letI : Fact p.Prime := ⟨hprime⟩
  let c₁ := ((2*(k+1+65):ℕ):ℝ)
  let z := max (10*c₁) (u+3)
  let E₁ := 2*(2*(z+1)+1)
  have huz : u+3 ≤ z := le_max_right _ _
  have hzc : 10*c₁ ≤ z := le_max_left _ _
  obtain ⟨den,L,hden,hL,j,q,hN,hD,sel,scale,small,run⟩ :=
    slotExactGaloisWitness (K := K) k T h hT e initial hbound hz hd he hprime pool hδ hδ1 hp hbdef K₀ e₀
      (algebraMap F₀ ℂ) D f hf c β hb' read v₁ v₂ hi span τ Γ hdet zero
  apply available den L hden hL j q hN hD sel scale small False
  intro E _ _ _ _ _ _ _ P F W B _ hcpl ρ action shifts m supply
  have count := slot_graph_moving_either (K := K) (E := E) (P := P) (j := j) (q := q) sel scale hk ef z
    (by linarith) ordinaryTargets (ordinary_data seed) (fun _ ht => ht.2) flux seed
    power E₁ c₁ K₁ C₁ le_rfl le_rfl hzc hC₁ (u+1) T₁ A₁ C₂ hT₁ (by linarith) (by linarith)
    B hcpl ρ shifts
  obtain ⟨A,hA,test⟩ := run (E := E) B hcpl ρ action count
  obtain ⟨ef₂,ηWeight,u₂,T₂,A₂,C₃,z₂,hη,hu₂,hT₂,huz₂,hzc₂,grids⟩ := supply A hA test
  obtain ⟨accuracy,hpos,applyGrid⟩ := imageGridComparison F₀ imag himag scale.m_top scale.D_top
    scale.log_R scale.log_D hk (Fin.pos (e 0)) p ef₂ z₂ ηWeight (by linarith) hη.le
    ordinaryTargets (ordinary_data seed) (fun _ ht => ht.2) flux seed
    ι e₀ A 3 (k+1) u₂ T₂ A₂ C₃ hT₂ hu₂ huz₂
  obtain ⟨E₀,K₂,C₀,b₀,cGrid,hE,hC,hb₀,hbz,hgrid,ready⟩ := grids accuracy hpos
  obtain ⟨power₂,toNodes⟩ := nodes_of_consecutive
    (k := k+1) (d := d₀) (p := p) (v₀ := v₀) («ι» := τ) (Γ := Γ)
    (origin := e₀) (tensor := A) scale K₀ D hDdet hnode
  obtain ⟨t,_,exclude⟩ := applyGrid power₂ E₀ c₁ K₂ C₀ hE le_rfl hzc₂ hC b₀ cGrid hgrid
  have hΓ : ∀ w, eval₂Hom τ Γ (A w) = τ (e₀ w) := fun w => congrFun hA w
  have bridge := receiveGrid_of_image scale hk (Fin.pos (e 0)) imag himag hη A 3 hb₀ hbz τ Γ hΓ
    (p := p) v₀
  have lifted := liftGrid_of_receive scale hk (Fin.pos (e 0)) (origin := e₀)
    (tensor := A) (gridPower := 3) hb₀ ef₂ (p := p) (v₀ := v₀) («ι» := τ) (Γ := Γ)
  have consecutive := consecutiveGrid_of_division (k := k+1) (d := d₀) (p := p)
    (v₀ := v₀) («ι» := τ) (Γ := Γ) (origin := e₀) (tensor := A) (b₀ := b₀)
    (e₁ := ef₂) scale cGrid
  obtain ⟨r,⟨hpp,S,idx,cond,grid,supplied⟩,ex,recv,liftedAt,consecutiveAt,nodesAt⟩ :=
    ((ready t).and_eventually (exclude.and (bridge.and (lifted.and
      (consecutive.and (toNodes cGrid)))))).exists
  have liftedGrid : LiftGrid F₀ m (fun r => degree b r (j r)) (k+1) d₀ p ef₂ power₂ E₀ K₂ C₀ accuracy ι e₀ A 3 b₀ cGrid (k+1) u₂ T₂ A₂ C₃ r K₀ D S τ Γ v₀ := liftedAt (recv (ex K₀ D S grid))
  have divided : DivisionGrid F₀ m (fun r => degree b r (j r)) (k+1) d₀ p ef₂ power₂ E₀ K₂ C₀ accuracy ι e₀ A 3 b₀ cGrid (k+1) u₂ T₂ A₂ C₃ r K₀ D S τ Γ v₀ := divisionGrid_of_lift (k := k+1) (d := d₀) (p := p) (j := r) (v₀ := v₀)
    (M := m) (D := fun r => degree b r (j r)) liftedGrid
  exact supplied (nodesAt (consecutiveAt divided))

#print axioms threeGridNode
end Q484.MixedSlots
