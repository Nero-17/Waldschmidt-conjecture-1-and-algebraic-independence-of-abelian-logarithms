import Q484.HeightFull.ChosenAlphaEstimates
import Q484.HeightFull.ChosenGoodRowsPure
import Q484.QuantFull.UniformAlphaRows
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.ChartPhysical Q484.Division Q484.Local
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true

open Q484.ReceivingFull Q484.Main Q484.Mixed
open Q484.CompareFull Q484.QuantTheta
open Q484.Tubes Q484.FourierCut
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

open Q484.MovingCompare Q484.Stopping NumberField IsDedekindDomain
open scoped NumberField
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

open Q484.General Q484.Criterion Q484.TraceNext Q484.OnePlaceFull Q484.Upper
set_option maxHeartbeats 50000000
set_option maxRecDepth 30000
open Q484.HeightGrid Q484.Tensor Q484.Crystal Q484.Spectral
theorem chosen_grid_alpha_at {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A}
    {n dim l : ℕ} {T ρ : Type} [Fintype T] [DecidableEq T] [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (N m aux p c s d w : ℕ) [NeZero N] [Fact p.Prime] [Fintype (BoundedFrequency l m)]
    [Nonempty (JetIndex l (jetOrder m))]
    (α b₀ cost H δ : ℝ) (hm : 1 ≤ m) (hd : 0 < δ) (hw : d+3 ≤ w) (hw' : 41 ≤ w)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F) (Q : vectorPoints E T F)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (fw : complexBallApproximation F) (hN : ¬p ∣ N)
    {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    (left right : J₀ → I₀) (factor : ℕ) (idx : Fin n ⊕ T → Option (MarkIndex I₀ J₀))
    (x : ∀ v, MarkParam I₀ J₀ → receiveField F p place v)
    (point : ∀ v, Fin n ⊕ T → receiveField F p place v)
    (hpoint : point = fun v => chartArgument left right factor (x v) ∘ idx) :
    let R := smoothR m
    let scale := precision α m aux
    let J := jetOrder m
    let cut := ⌈42 * scale⌉₊
    let limit := scale*R^(b₀-1)
    let χ := fun u : BoundedFrequency l m => sourceTorusFreq ιe u
    let weights := fun u => gridWeight ιe (χ u)
    5 ≤ R → H ≤ (2:ℝ)^R → δ⁻¹ ≤ (2:ℝ)^R → (p:ℝ) ≤ (2:ℝ)^R → (s:ℝ) ≤ R^64 →
    ∀ (bits : ℕ) (q : BoundedFrequency l m → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F),
    (bits:ℝ) ≤ m * R^(d+3) →
    let Y := FullGrid (Fin n ⊕ T) N
    let h := mixedDirectionIndex bix ιe
    let P₀ := fun u y (j : Fin l → ℕ) => mixedGridPolynomial bix h C D label y cut (max J (∑ i, j i)) (q (u : BoundedFrequency l m)) j
    let a₀ := fun u (x : FullGrid (Fin n ⊕ T) N) => letterCoeff (q (u : BoundedFrequency l m))
      (mixedCoordinates bix h C D ((x.1.val:F)/N) (fun i => (gridBlock Q label x (i.map bix)).1))
    let t := fun (u : BoundedFrequency l m) y => torusJet (pureColumnValue bix label y) (pureColumnFreq bix ιe u)
      (fun i => (pureColumnWeight bix ιe u i : F))
    let a := fun u y => Q484.Mixed.jetConvolution (a₀ u y) (t u y)
    let P := fun u y => Q484.Mixed.jetConvolution (P₀ u y) (fun j => MvPolynomial.C (t u y j))
    let t₀ := ιe.symm (.inl ())
    let W₁ := fun u => markedWeight (Fin n) (χ u) t₀ (fun i => (weights u i : F))
    let b := fun u y => torusJet (gridTorus label Q y) (χ u) (fun i => (weights u i : F))
    let Z := fun u (y : Y) j => correctedTorusJet (Fin n) y.1.val N (gridRoot label y) (χ u) t₀ (W₁ u) cut j
    let ev := fun v => (MvPolynomial.eval (point v)).comp (MvPolynomial.map (algebraMap F (receiveField F p place v)))
    jetRowCosts p place J (fun u y j (_ : Unit) => Q484.Mixed.jetConvolution (a u y) (b u y) j)
      R c ((m:ℝ)*R^cost*Real.log 2) (min limit ((m:ℝ)*R^cost)) ((m:ℝ)*R^cost) →
    jetRowCosts p place J (fun u y j d => (Q484.Mixed.jetConvolution (P u y) (Z u y) j).coeff d)
      R s limit limit limit →
    ∀ (shift : Ideal (𝓞 F) → Fin n ⊕ T → ZMod N) (except : ↥(primesOverFinset place (𝓞 F)) → Finset Y) (ε : ℝ),
    let bound := (2:ℝ)^bits * (max 1 H)^⌊(m:ℝ)*R^(d+3)⌋₊ / δ^J * (p:ℝ)^J
    J ≤ cut → 1 ≤ (p:ℝ) → 1 ≤ (p:ℝ)*(p:ℝ)⁻¹ →
    2*(cut+J)+cut+(cut+J*1) ≤ ⌊scale*R^b₀⌋₊ →
    max (ε*(p:ℝ)^J) (bound*((1/2:ℝ)^(cut+1)*(p:ℝ)^J)) ≤ (2:ℝ)^(-40*scale) →
    (∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ 2*(cut+J)+cut) →
    (∀ v, (except v).card * ⌊R⌋₊^40 ≤ Fintype.card Y) →
      (∀ x : Y, x.1.val ≤ N) →
      (0 < (p:ℝ)⁻¹) → (p:ℝ)⁻¹ ≤ 1 → ((p:ℝ)⁻¹)^(p-1) ≤ (p:ℝ)⁻¹ →
      (∀ t : ↥(primesOverFinset place (𝓞 F)), ‖(p : receiveField F p place t)‖ = (p:ℝ)⁻¹) →
      (∀ t : ↥(primesOverFinset place (𝓞 F)), ∀ i : T, ‖point t (.inr i)‖ ≤ (p:ℝ)⁻¹/2) →
      (∀ x i, (gridRoot label x i : F)^N = 1) →
      (∀ (t : ↥(primesOverFinset place (𝓞 F))) (x : Y) i, algebraMap F (receiveField F p place t) (gridTorus label Q x i : F) =
        NormedSpace.exp ((((markAddEquiv (shift t.val) x).1.val : receiveField F p place t) / N) * point t (.inr i)) *
        algebraMap F (receiveField F p place t) (gridRoot label (markAddEquiv (shift t.val) x) i : F)) →
      (∀ (v₀ : ↥(primesOverFinset place (𝓞 F))) u x, x ∉ except v₀ → ∀ j, (∑ i, j i) ≤ J →
       ‖algebraMap F (receiveField F p place v₀) (a u x j) - ev v₀ (P u (markAddEquiv (shift v₀.val) x) j)‖ ≤ ε ∧
       ‖ev v₀ (P u (markAddEquiv (shift v₀.val) x) j)‖ ≤ bound) →
    let recvHeight := (m:ℝ)*R^(w+2)
    let M := max (min limit ((m:ℝ)*R^cost)) (recvHeight + R^192)
    let deleted := Fintype.card (JetIndex l J) * (Fintype.card Y / ⌊R⌋₊^40)
    ChosenAlphaResult J (receiveField F p place) (fun v => algebraMap F (receiveField F p place v)) left right factor idx x (fun v => (markAddEquiv (shift v.val)).toEquiv)
      (fun u y => Q484.Mixed.jetConvolution (P u y) (Z u y))
      (fun u y => Q484.Mixed.jetConvolution (a u y) (b u y)) p c s deleted (fun v _ => except v)
      R ((m:ℝ)*R^cost*Real.log 2) ((m:ℝ)*R^cost) limit limit M scale := by
  subst point
  intro R scale J cut limit χ weights hR hh hi hp hs bits q hbits
    Y h P₀ a₀ t a P t₀ W₁ b Z ev tru pol shift except ε bound hc hB hBr hD herr hP
    hbad hrw hr hr1 hrad hpv hu hζ hy ha recvHeight M deleted
  have hR₀ : 0 < R := by linarith
  have hheight : 0 ≤ recvHeight := by unfold recvHeight; positivity
  have hscale : 0 ≤ scale := by unfold scale precision; positivity
  have hgood : max 1 (bound * (p:ℝ)^J) ≤ (2:ℝ)^recvHeight := by
    refine max_le (Real.one_le_rpow (by norm_num) hheight) ?_
    unfold bound
    rw [mul_assoc,← pow_add, ← two_mul]
    exact chosenPureFixed hm hd hw hw' hR hh hi hp hbits
  have hr' : 0 < ⌊R⌋₊^40 := pow_pos (Nat.floor_pos.mpr (by linarith)) _
  exact chosen_alpha_costs (G:=Y) (Ω:=BoundedFrequency l m) (d:=l) (J:=J) p place recvHeight fw R (by linarith) c s hs
    _ _ _ _ _ _ left right factor idx x (fun v => (markAddEquiv (shift v)).toEquiv)
    a P hN hr hr1 hpv hrad hu (fun y => y.1.val) (gridRoot label) (gridTorus label Q)
    hζ hy χ t₀ weights (fun v _ => except v) hscale hBr hc hB herr ha hheight hgood tru pol deleted
    (fun v _ => Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hr').mpr (hbad v)))
#print axioms chosen_grid_alpha_at
end Q484.QuantTheta
