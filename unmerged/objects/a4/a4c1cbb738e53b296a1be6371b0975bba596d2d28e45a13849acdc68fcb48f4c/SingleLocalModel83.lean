import Q484.SignedFull.SingleGridAligned83
import Q484.SignedFull.SingleRetained83
import Q484.HeightFull.Rank61SingleSymbolic
import Q484.HeightFull.Rank61SingleModel
import Q484.MixedFull.ProductAnalytic

namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix
open Q484.Height.MarkedProjection Q484.Main Filter
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency true
variable {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {H : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (H i)] [∀ i, IsEmpty (H i)]
    {r d d₀ : ℕ}
local notation "J" => PairIndex I
local noncomputable instance diagPairEq83 : DecidableEq (PairIndex I) := fun a b => Classical.propDecidable (a = b)
theorem rank83SingleLocalModel
    {D E : ℝ} {target : Option ℝ} {K Cside C : ℝ}
    (e : Fin d ≃ SingleCol I J) (idx : Fin d₀ ≃ Col I J) (row col : J → I)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (depth u v : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (hτ : U.det ≠ 0)
    (hU : ∀ w : ℂ × ℂ, U *ᵥ periodPair w = periodPair (U.det • Ω.symm w))
    (hdet : U.det = 2 * Real.pi * Complex.I)
    (P : FW.Periods) (ha : (Ω (1,0)).1 = P.a) (hb : (Ω (0,1)).1 = P.b)
    (curve : EllipticChart H) (simple : ∀ z, curve.S z = 0 → deriv curve.S z ≠ 0)
    (zeros : ∀ z, curve.S z = 0 → ∃ j, z = FW.period P j)
    (n : ℕ) (hn : 0 < n) (hd : 0 < d) (hr : 0 < r) (hu : 41 ≤ u) (hv : 154 ≤ v)
    (side : ((u+v+50:ℕ):ℝ) ≤ Cside) (cost : ((u+v+50:ℕ):ℝ) ≤ C)
    (loss : target.elim 2 (fun t => max (E+3) t + 4) ≤ (u:ℝ)) :
    ∃ power : ℕ, ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^(2*r))] [Nonempty (Fin ⌈(X m)^3⌉₊)],
    let N := m^(2*r)
    let R := smoothR m
    let Y := Multiplicative (Fin d → ZMod N)
    let P₀ := (m:ℝ)*D^(2*exponent d (2*r))
    (m:ℝ) ≤ P₀ → P₀*R^(u+v+50) ≤ (m:ℝ)^2 → (2:ℝ)^30 * (2*d+2:ℕ) ≤ K →
    ∀ (L : ℕ) (_ : 1 ≤ L) (_ : L ≤ m^depth) (x : MarkParam I J → Fin L)
      {F : Type} [Field F] [NumberField F] (σ : F →ₐ[ℚ] ℂ)
      (σ₀ : F →+* ℂ) (ζ : F) (χ : Y → Y →* Fˣ)
      (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
      (hχ : Function.Injective χ) (hval : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
      {A B : Type} [AddCommGroup A] [AddCommGroup B]
      (β β' : killedBy N B ≃+ ZMod N × ZMod N) (coord : B → Fin 3 → F)
      (root : ZMod N ≃+ killedBy N (Additive Fˣ)) (rr : ZMod N ≃+ ZMod N)
      (cop : n.Coprime N) (expE : (ℂ × ℂ) →+ A) (ι : B →+ A)
      (period : ∀ w : ℤ × ℤ, ι (β'.symm ((w.1 : ZMod N),(w.2 : ZMod N))).val =
        expE (Ω ((w.1:ℂ)/N,(w.2:ℂ)/N)))
      (g₂ : F) (hg : σ g₂ = curve.g₂)
      (hc : ∀ b z t, b ≠ 0 → expE (z,t) = ι b →
        curve.S z ≠ 0 ∧ ∀ j : Fin 3, σ (coord b j) = ![t - curve.ζ z, curve.X z, curve.Y z] j)
      (chart : Finset Y) (_ : chart.card * ⌊R⌋₊^40 ≤ Fintype.card Y),
    (∀ t ∉ chart, let w := (t.toAdd ∘ e.symm) ∘ collapseCol
      let w' := chosenBasisChange β β' rr w
      (∀ i, chosenGeneratorBase β' w' i ≠ 0) ∧
      (∀ j, σ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
        Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) * (2 * Real.pi * Complex.I / (N:ℂ))))) →
    let node := fun i => gridNode F (x i)
    let diagMap := e.symm ∘ collapseCol ∘ idx
    let point := fun t : Y => chosenGeneratorPoint idx β coord (fun b => ((root b).val.toMul : F))
      (Multiplicative.ofAdd (t.toAdd ∘ diagMap))
    let act := rank61SingleAct (I:=I) β β' rr n cop
    let hn₀ : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    let M := (2 * Real.pi * Complex.I : ℂ) •
      ((singleMatrix (markedIncrementMatrix row col (fullPoint a (some x)) (n:ℂ) hn₀ Ω U hτ)).submatrix e e)ᵀ
    let h₀ := fun j : Fin (2*r) → Fin d => eval node (coefficients row col r f a F (selectCol ∘ e ∘ j))
    ∀ q : (Fin (2*r) × Fin ⌈(X m)^3⌉₊) → BoundedFrequency d m →
        MvPolynomial (ChosenGenerator I J) (MvPolynomial (MarkParam I J) F),
    (∀ b w, let p := MvPolynomial.map σ.toRingHom (MvPolynomial.map (eval node) (q b w))
      (p.totalDegree:ℝ) ≤ P₀*R^u ∧ ∀ j, ‖p.coeff j‖ ≤ Real.exp (P₀*R^u)) →
    let left := fun b w => productJet (jetOrder m) (fun y : Y =>
      rank61SingleSymbolic idx e row col (chosenGeneratorField (n:F) g₂) (point y) (q b w))
    LocalModel D E target power K Cside C (orbitGridUnit e act)
      (globalFullTransform (fun _ : Fin (2*r) => M) (fun j => σ (h₀ j))) σ.toRingHom divisionQ (fun _ => χ) h₀ ζ
      (fun b w => (left b w).map (eval node)) := by
  run_tac do dbg_trace "LP_TACTIC 81"
  have hω : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := hdet ▸ hτ
  run_tac do dbg_trace "LP_TACTIC 82"
  obtain ⟨power,model⟩ := rank61SingleModel (D:=D) (E:=E) (target:=target) (K:=K)
    (Cside:=Cside) (C:=C) (r:=r) e row col f a depth U Ω hτ hU _ hω
  run_tac do dbg_trace "LP_TACTIC 84"
  refine ⟨power,?_⟩
  filter_upwards [model,rank83SingleRetained e idx n hn.ne' Ω U hτ P ha hb curve simple zeros row col a
    depth (2*r) u v hU hd (by omega) hu hv,smooth_top.eventually (eventually_ge_atTop 1)] with m run reg hR
  run_tac do dbg_trace "LP_TACTIC 87"
  intro nz ne N R Y P₀ hP hsize hK L hl hL x F _ _ σ σ₀ ζ χ hζ hroot hχ hval A B _ _ β β' coord
    root rr cop expE ι period g₂ hg hc chart count good node diagMap point act hn₀ M h₀ q hq left
  run_tac do dbg_trace "LP_TACTIC 89"
  obtain ⟨cut,S,η,hcut,htube,ret⟩ := reg
  run_tac do dbg_trace "LP_TACTIC 90"
  have start := ret P₀ _ Cside hP hsize loss side L hl hL x 0
    (by simpa using mul_nonneg ((Nat.cast_nonneg m).trans hP) (pow_nonneg (smoothR_pos m).le u))
    (fun j => by simp [Real.exp_nonneg])
  run_tac do dbg_trace "LP_TACTIC 93"
  have pos := start.1
  run_tac do dbg_trace "LP_TACTIC 94"
  have small := start.2.1
  run_tac do dbg_trace "LP_TACTIC 95"
  have vert := start.2.2.1
  run_tac do dbg_trace "LP_TACTIC 96"
  have price := start.2.2.2.1
  run_tac do dbg_trace "LP_TACTIC 97"
  refine run L hl hL x n hn₀ σ act σ₀ ζ χ hζ hroot hχ hval left _ small pos hR vert hK price ?_
  run_tac do dbg_trace "LP_TACTIC 98"
  intro b w
  let p := MvPolynomial.map σ.toRingHom (MvPolynomial.map (eval node) (q b w))
  run_tac do dbg_trace "LP_TACTIC 100"
  have info := ret P₀ _ Cside hP hsize loss side L hl hL x p (hq b w).1 (hq b w).2
  run_tac do dbg_trace "LP_TACTIC 101"
  have kept := info.2.2.2.2.1
  run_tac do dbg_trace "LP_TACTIC 102"
  have err := info.2.2.2.2.2.1
  run_tac do dbg_trace "LP_TACTIC 103"
  have weight := (ret P₀ _ C hP hsize loss cost L hl hL x p (hq b w).1 (hq b w).2).2.2.2.2.2.2.1
  let z := fun y i => eval node (rank61SingleSymbolic idx e row col (chosenGeneratorField (n:F) g₂)
    (point y) (q b w) i)
  run_tac do dbg_trace "LP_TACTIC 106"
  refine ⟨z,chart,cut,S,η,_,_,_,?_,count,hcut,kept,err,weight,htube,?_⟩
  · exact evalProductJet («J»:=jetOrder m) node (fun y : Y => rank61SingleSymbolic idx e row col (chosenGeneratorField (n:F) g₂) (point y) (q b w))
  run_tac do dbg_trace "LP_TACTIC 108"
  intro y hy t _ i _
  unfold z
  run_tac do dbg_trace "LP_TACTIC 110"
  rw [rank61SingleSymbolic_eval]
  run_tac do dbg_trace "LP_TACTIC 111"
  have hnσ : σ.toRingHom (n:F) ≠ 0 := by rw [map_natCast]; exact hn₀
  run_tac do dbg_trace "LP_TACTIC 112"
  have jet := singleGridAligned83 idx β coord root curve β' rr σ.toRingHom n cop hn
    hnσ Ω U hτ hdet expE ι period ℂ e row col g₂ hg a x
    (MvPolynomial.map (eval node) (q b w)) y hc (good y hy).1 (good y hy).2 i
  run_tac do dbg_trace "LP_TACTIC 115"
  exact jet
#print axioms rank83SingleLocalModel
end Q484.CompareFull.Split
