import Q484.HeightFull.ChosenTwoCosts
import Q484.HeightFull.ChosenRowClose
namespace Q484.HeightGrid
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Division Q484.Mixed Q484.Crystal Q484.Criterion Q484.Readout
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
def ChosenAlphaResult {I V F W S : Type} [Field F] [NumberField F]
    {d : ℕ} (J : ℕ)
    [DecidableEq I] [Fintype I] (K : W → Type) [∀ w, NormedField (K w)] [∀ w, IsUltrametricDist (K w)]
    (σ : ∀ w, F →+* K w)
    {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀] [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)] (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (x : ∀ w, MarkParam I₀ J₀ → K w) (shift : W → Equiv.Perm I)
    (poly : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (a : S → I → (Fin d → ℕ) → F) (q c s₀ deleted : ℕ)
    (except : W → S → Finset I)
    (R costU arch polyCost polyArch M P : ℝ) : Prop :=
    let Y := JetIndex d J × I
    let raw := fun u => productJet J (a u)
    let op := fun v u => waveShear (productPerm d J (shift v)) (productJet J (poly u))
    let mask := fun v u => (Finset.univ (α := JetIndex d J)) ×ˢ except v u
    let e := ⌈M / (Real.log q / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log q / Real.log 2)⌉₊ + 1
    let archT := (2:ℝ)^polyArch
    let costT := 2 * polyCost
    ∃ T : Matrix Y Y F, ((1 - T).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (s₀:ℝ)) ∧
    let corr := fun v => waveShear (productPerm d J (shift v)) T
    let archU := (2:ℝ)^arch
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2
    let costLift := 2 * (e:ℝ) * Real.log q + Real.log (max 1 archLift)
    ∃ U : Matrix Y Y F, ∃ lift : W → S → Matrix Y Y F,
    let repl : W → S → Matrix Y Y (MvPolynomial V F) := fun v u => eraseRows (mask v u) (op v u) * (corr v).map (C : F →+* MvPolynomial V F) + (lift v u).map C
    let family : F → Prop := fun z => ∃ v u i j m₀, (repl v u i j).coeff m₀ = z
    (∀ v u i j, ∃ t : 𝓞 F, ((q^(2*e):ℕ):F) * lift v u i j = algebraMap (𝓞 F) F t) ∧
    ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) ∧
    (∀ v u, (lift v u).rank ≤ deleted + (1 - U).rank + (1 - T).rank) ∧
    (∀ v u, ((lift v u).rank : ℝ) * R^31 ≤ (deleted:ℝ) * R^31 + (Fintype.card Y : ℝ) * (2 * (c:ℝ) + 2 * (s₀:ℝ))) ∧
    (∀ (τ : F →+* ℂ) u i j, ‖τ ((raw u * U) i j)‖ ≤ archU) ∧
    (∀ v (τ : F →+* ℂ) u i j m₀, ‖τ ((repl v u i j).coeff m₀)‖ ≤ archT + archLift) ∧
    jointEnvelope family (costT + costLift + Real.log 2) ∧
    jointEnvelope (fun z => (∃ u i j, (raw u * U) i j = z) ∨ family z)
      (costU + (costT + costLift + Real.log 2)) ∧

    jointEnvelope (fun z => ∃ u i j, (raw u * U) i j = z) costU ∧
    (∀ v u i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ v ((raw u * U) i j))
      (eval (x v) (MvPolynomial.map (σ v) (chartSubstitution row col scale idx (repl v u i j))))) ∧
    ∀ {L : Type} [Field L] [NumberField L] [Algebra L F] [IsScalarTower ℚ L F]
      (r : ℕ) (marks : MarkIndex I₀ J₀ → ℤ)
      {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List S),
      Q484.Signed.Direct.TrimmedSample (Base := L) row col r marks H₀ N radius digits K σ x
        (fun v u => (repl v u).map (chartSubstitution row col scale idx)) (fun u => raw u * U) 1
        (fun _ => waveShear (Equiv.refl Y) (1 : Matrix Y Y F)) (fun _ _ => 0) 0 1 1 M P

set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
theorem chosen_alpha_costs {F G U T Ω : Type} [Fintype U] [Fintype T] [Field F] [NumberField F]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G] [Fintype Ω]
    {d J : ℕ} [Nonempty (JetIndex d J)]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (recvHeight : ℝ)
    (fw : complexBallApproximation F)
    (R : ℝ) (hR : 2 ≤ R) (c s₀ : ℕ) (hs : (s₀:ℝ) ≤ R^64) (costU recv arch polyCost polyRecv polyArch : ℝ)
    {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    (left right : J₀ → I₀) (factor : ℕ) (idx : U ⊕ T → Option (MarkIndex I₀ J₀)) :
    ∀ (x : ∀ v, MarkParam I₀ J₀ → receiveField F p place v) (shift : Ideal (𝓞 F) → Equiv.Perm G),
    let point := fun v => chartArgument left right factor (x v) ∘ idx
    ∀ (a : Ω → G → (Fin d → ℕ) → F) (P : Ω → G → (Fin d → ℕ) → MvPolynomial (U ⊕ T) F)
    {N cut : ℕ} (hN : ¬p ∣ N)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hpv : ∀ v, ‖(p : receiveField F p place v)‖ = (p:ℝ)⁻¹) (hrad : r^(p-1) ≤ (p:ℝ)⁻¹)
    (hu : ∀ v i, ‖point v (.inr i)‖ ≤ r/2) (row : G → ℕ)
    (ζ y₀ : G → T → Fˣ) (hζ : ∀ y i, (ζ y i : F)^N = 1)
    (hy : ∀ v y i, algebraMap F (receiveField F p place v) (y₀ y i : F) =
      NormedSpace.exp (((row (shift v.val y) : receiveField F p place v) / N) * point v (.inr i)) *
        algebraMap F (receiveField F p place v) (ζ (shift v.val y) i : F))
    (χ : Ω → T → ℤ) (t : Fin d) (weights : Ω → Fin d → ℤ)
    (except : ↥(primesOverFinset place (𝓞 F)) → Ω → Finset G)
    {A B ε scale : ℝ} (hscale : 0 ≤ scale) (hBr : 1 ≤ B*r) (hc : J ≤ cut) (hB : 1 ≤ B)
    (herr : max (ε*B^J) (A*((1/2:ℝ)^(cut+1)*B^J)) ≤ (2:ℝ)^(-40*scale)),
    let φ := fun v => (eval (point v)).comp (MvPolynomial.map (algebraMap F (receiveField F p place v)))
    let w := fun u i => (weights u i : F)
    let b := fun u y => torusJet (y₀ y) (χ u) (w u)
    let Q := fun u y => correctedTorusJet U (row y) N (ζ y) (χ u) t (markedWeight U (χ u) t (w u)) cut
    (∀ v u y, y ∉ except v u → ∀ j, (∑ i, j i) ≤ J →
      ‖algebraMap F (receiveField F p place v) (a u y j) - φ v (P u (shift v.val y) j)‖ ≤ ε ∧
      ‖φ v (P u (shift v.val y) j)‖ ≤ A) →
    (0 ≤ recvHeight) → max 1 (A*B^J) ≤ (2:ℝ)^recvHeight →
    let Zrow := fun u y => Q484.Mixed.jetConvolution (a u y) (b u y)
    let poly := fun u y => Q484.Mixed.jetConvolution (P u y) (Q u y)
    jetRowCosts p place J (fun u y k (_ : Unit) => Zrow u y k) R c costU recv arch →
    jetRowCosts p place J (fun u y k m => (poly u y k).coeff m) R s₀ polyCost polyRecv polyArch →
    let M := max recv (recvHeight + R^192)
    ∀ (deleted : ℕ), (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) →
    ChosenAlphaResult J (receiveField F p place) (fun v => algebraMap F (receiveField F p place v)) left right factor idx x (fun v => shift v.val) poly Zrow p c s₀ deleted except
      R costU arch polyCost polyArch M scale := by
  intro x shift point a P N cut hN r hr hr1 hpv hrad hu row ζ y₀ hζ hy χ t weights except
    A B ε scale hscale hBr hc hB herr φ w b Q ha hv hgood Zrow poly data pdata M deleted hbad
  have h := chosenRowClose (J:=J) (cut:=cut) (A:=A) (B:=B) (ε:=ε) (scale:=scale) (primesOverFinset place (𝓞 F)) (receiveField F p place) (fun v => algebraMap F (receiveField F p place v)) point shift a P (Fact.out : p.Prime) hN hr hr1 hpv hrad hu row ζ y₀ hζ hy χ t weights except hscale hBr hc hB herr ha
  have hM : 0 ≤ M := le_trans (by positivity : 0 ≤ recvHeight + R^192) (le_max_right _ _)
  exact chosen_two_costs (I:=G) (S:=Ω) (F:=F) (d:=d) (J:=J) p place recvHeight fw R hR c s₀ hs costU recv arch Zrow data left right factor idx poly
    polyCost polyRecv polyArch pdata hv scale M hscale hM (le_max_left _ _) (le_max_right _ _)
    x (fun v => shift v.val) except deleted hbad (fun v u y hy j hj => (h v u y hy j hj).1)
    (fun v u y hy j hj => (h v u y hy j hj).2.trans hgood)
#print axioms chosen_alpha_costs
end Q484.HeightGrid
