import Q484.HeightFull.Rank61SingleCoeffs
import Q484.HeightFull.OrbitGridBox
import Q484.SignedFull.SplitActualPhase

import Q484.HeightFull.ChosenGridDirection
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Filter Matrix
open scoped Classical
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
set_option maxHeartbeats 1600000
theorem rank61SinglePowerScaled {d : ℕ} (e : Fin d ≃ SingleCol I J) (row col : J → I)
    (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (D : ℕ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) (s : ℂ) (hs : s ≠ 0) :
    ∃ b : ℕ, ∀ᶠ m : ℕ in atTop, ∀ L : ℕ, 1 ≤ L → L ≤ m^D →
    ∀ (x : MarkParam I J → Fin L) (n : ℂ) (hn : n ≠ 0),
    let M := s • ((singleMatrix (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)).submatrix e e)ᵀ
    ∀ {F : Type} [Field F] [CharZero F] (σ : F →ₐ[ℚ] ℂ),
    ∃ V : Matrix (Fin d) (Fin d) ℂ, V * M = 1 ∧
      (∀ j : Fin (2*r) → Fin d, ‖σ (eval (fun i => gridNode F (x i))
        (coefficients row col r f a F (selectCol ∘ e ∘ j)))‖ ≤ (m:ℝ)^b) ∧
      (∀ i j, ‖M i j‖ ≤ (m:ℝ)^b) ∧ (∀ i j, ‖V i j‖ ≤ (m:ℝ)^b) := by
  obtain ⟨b,hb⟩ := rank61SingleBounds e row col a D Ω U hτ hU
  refine ⟨max (b+1) (1+D*fixedDegree row col r f a), ?_⟩
  filter_upwards [hb,chosenGridOrigin row col r f a D,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop).eventually
      (eventually_ge_atTop (max ‖s‖ ‖s⁻¹‖))] with m hm hq h1 hbound
  intro L hl hL x n hn M F _ _ σ
  obtain ⟨V,he,hM,hV⟩ := hm L hl hL x n hn
  have h1' : (1:ℝ) ≤ m := by exact_mod_cast h1
  have bound (u v : ℂ) (hu : ‖u‖ ≤ (m:ℝ)) (hv : ‖v‖ ≤ (m:ℝ)^b) :
      ‖u • v‖ ≤ (m:ℝ)^(max (b+1) (1+D*fixedDegree row col r f a)) := by
    refine le_trans ?_ (pow_le_pow_right₀ h1' (le_max_left (b+1) _))
    rw [norm_smul,pow_succ']
    exact mul_le_mul hu hv (norm_nonneg _) (by positivity)
  refine ⟨s⁻¹ • V,?_,fun j => (hq σ L hl hL x (selectCol ∘ e ∘ j)).trans (pow_le_pow_right₀ h1' (le_max_right _ _)),
    fun i j => bound s _ ((le_max_left _ _).trans hbound) (hM i j),
    fun i j => bound s⁻¹ _ ((le_max_right _ _).trans hbound) (hV i j)⟩
  unfold M
  rw [smul_mul_assoc,mul_smul_comm,inv_smul_smul₀ hs,he]

#print axioms rank61SinglePowerScaled
end Q484.HeightGrid

namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384




open Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix
open Filter
variable {r d : ℕ}
theorem rank61SingleModel
    {E : ℝ} {target : Option ℝ} {K Cside C : ℝ}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ SingleCol I J) (row col : J → I)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (depth : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (hτ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) (s : ℂ) (hs₀ : s ≠ 0) :
    ∃ power : ℕ, ∀ᶠ m : ℕ in atTop, ∀ (D : ℝ) [NeZero (m^(2*r))] [Nonempty (Fin ⌈(X m)^3⌉₊)]
    (L : ℕ) (_ : 1 ≤ L) (_ : L ≤ m^depth) (x : MarkParam I J → Fin L)
    (n : ℂ) (hn : n ≠ 0)
    {F : Type} [Field F] [NumberField F] (σ : F →ₐ[ℚ] ℂ)
    (act : CoordinateAut (SingleCol I J) (m^(2*r)))
    (σ₀ : F →+* ℂ) (ζ : F) (χ : (Multiplicative (Fin d → ZMod (m^(2*r)))) → (Multiplicative (Fin d → ZMod (m^(2*r)))) →* Fˣ)
    (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (m^(2*r)))) (hroot : ζ ^ (m^(2*r)) = 1)
    (hχ : Function.Injective χ)
    (hval : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (left : (Fin (2*r) × Fin ⌈(X m)^3⌉₊) → BoundedFrequency d m → Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) (MvPolynomial (MarkParam I J) F))
    (ℓ : ℕ) (hℓ : ℓ ≤ m^2) (hl : 0 < ℓ) (hs : 1 ≤ smoothR m)
    (hn' : ℓ * ⌊smoothR m⌋₊ ^ 40 ≤ m^(2*r)) (ha : (2:ℝ)^30 * (2*d+2:ℕ) ≤ K),
    let R := ⌊smoothR m⌋₊
    let P := (m:ℝ)*D^(2*exponent d (2*r))
    let node := fun i => gridNode F (x i)
    let w := fun j : Fin (2*r) → Fin d => coefficients row col r f a F (selectCol ∘ e ∘ j)
    let M := s • ((singleMatrix (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)).submatrix e e)ᵀ
    let h₀ := fun j => eval node (w j)
    (3 * (ℓ * R ^ 40) : ℕ) ≤ P*(smoothR m)^Cside →
    (∀ (b : (Fin (2*r) × Fin ⌈(X m)^3⌉₊)) (u : BoundedFrequency d m),
      ∃ (z : (Multiplicative (Fin d → ZMod (m^(2*r)))) → (Fin d → ℕ) → F) (chart cut : Finset (Multiplicative (Fin d → ZMod (m^(2*r)))))
        (S : Set (Fin d → ℝ)) (η : ℝ) (H bits : ℕ) (p : (Fin d → ℂ) → ℂ),
      (left b u).map (eval node) = shiftedJet (jetIndices d (jetOrder m)) (globalJetOrder (Multiplicative (Fin d → ZMod (m^(2*r)))) d (jetOrder m)) 1 z ∧
      chart.card * R^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^(2*r)))) ∧ cut.card * R^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^(2*r)))) ∧
      retainedJets S η ℓ H bits (jetOrder m) (symbolDirections M) p ∧
      (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))):ℝ)*(1/2:ℝ)^bits ≤ (2:ℝ)^(-(P*(smoothR m)^(target.elim 2 (fun t => max (E+3) t + 4)))) ∧
      (2*(m:ℝ)^2+1)^d * 2^H ≤ 2^(P*(smoothR m)^C) ∧
      (∀ y ∉ cut, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint y.toAdd)) Sᶜ) ∧
      ∀ y ∉ chart, let v := act (y.toAdd ∘ e.symm);
        3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint (v ∘ e))) Sᶜ →
        ∀ i : Fin d → ℕ, (∑ j, i j) ≤ jetOrder m →
          σ (z y i) = holoMultiDeriv (symbolDirections M) i p
            (fun j => (Q484.FourierCut.gridPoint (residuePoint (v ∘ e)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) →
    LocalModel D E target power K Cside C (orbitGridUnit e act)
      (globalFullTransform (fun _ : Fin (2*r) => M) (fun j => σ (h₀ j))) σ.toRingHom divisionQ (fun _ => χ) h₀ ζ
      (fun b u => (left b u).map (eval node)) := by
  obtain ⟨power,hpow⟩ := rank61SinglePowerScaled e row col r f a depth Ω U hτ hU s hs₀
  refine ⟨power,?_⟩
  filter_upwards [hpow] with m hm
  intro D _ _ L hL hdepth x n hn F _ _ σ act σ₀ ζ χ hζ hroot hχ hval left ℓ hℓ hl hs hn' ha
  intro R P node w M h₀ hside jets
  obtain ⟨V,hVM,hh,hM,hV⟩ := hm L hL hdepth x n hn σ
  obtain ⟨κ,hκ,phases⟩ := divisionFrequencies (α := Fin (2*r)) («β» := Fin ⌈(X m)^3⌉₊) σ₀ ζ hζ hroot χ hval σ.toRingHom (orbitGridUnit e act)
  refine Q484.Mixed.Split.model_of_signed D E target power K Cside C (orbitGridUnit e act) _
    σ.toRingHom divisionQ (fun _ => χ) h₀ ζ (fun b u => (left b u).map (eval node))
    κ (fun _ => M) (fun _ => V) (fun _ => hχ) hκ (fun _ => hVM) rfl hh (fun _ => hM) (fun _ => hV)
    ℓ (2*d+2) hl hs hn' ha hside (fun _ y => (orbitGridUnit e act).val.mulVec y.toAdd)
    (fun b => (phases b).1) (fun b => (phases b).2.2) ?_
  intro b u
  obtain ⟨z,chart,cut,S,η,H,bits,p,he,hc,ht,hjet,hε,hW,htube,hg⟩ := jets b u
  exact orbitGridBox σ.toRingHom e act M V hVM hl (Nat.floor_pos.mpr hs) hn' hℓ
    (Equiv.refl (Multiplicative (Fin d → ZMod (m^(2*r))))) (fun y => residuePoint y.toAdd) (fun _ => rfl)
    ((left b u).map (eval node)) z he chart cut (keep := fun y => y ∉ chart) hc ht p hjet hε hW
    (fun _ h => h) htube hg

#print axioms rank61SingleModel
end Q484.CompareFull.Split


