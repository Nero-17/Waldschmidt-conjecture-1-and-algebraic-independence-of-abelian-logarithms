import Q484.JointCrystal.ManyPairCanonicalData
import Q484.JointCrystal.PurePairFrame
import Q484.SingleCrystal.ChainWidePhysical
import Q484.SingleCrystal.ChainWindowRates
open Q484.PositiveSection Q484.ChartPhysical Q484.Scales Q484.CompareFull Q484.MovingCompare Q484.QuantTheta
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open Q484.General Q484.Stopping Q484.Corners Q484.Upper Q484.Quant Q484.Mixed Q484.Smooth Q484.Arch
open scoped Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
theorem manyPairPhysicalData {I L F : Type} {K : I → Type} [Fintype I] [∀ i, Fintype (K i)]
    [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F] [IsScalarTower ℚ L F]
    {d : ℕ}

    [FiniteDimensional L F] [IsGalois L F] [Fintype (F ≃ₐ[L] F)]
    {S : Type} [Fintype S] [DecidableEq S] {n m : ℕ} [NeZero (m^(2*n))]
    (D dPhys exponent cc b₀ n₀ D₀ d₁ : ℕ) {Q₀ F₀ B₁ : ℝ}
    (hQ : 1 ≤ Q₀) (hF : 0 ≤ F₀)
    (hd : 0 < d) (hm : 1 ≤ m) (hrm : 2 ≤ smoothR m)
    (hdPhys : max (2*n+75) (b₀+3) ≤ dPhys)
    (reg : RegisterBound d dPhys m B₁)
    (h : Fin d ≃ Q484.CrystalFull.Letter S)
    (u₀ : Q484.CrystalFull.Frame ℂ) (v₀ : S → Q484.CrystalFull.Frame ℂ)
    (S₀ : AddSubgroup ((Fin (2*n) → Q484.CrystalFull.Letter S) → ZMod (m^(2*n))))
    (ρ : (F ≃ₐ[L] F) →* CoordinateAut (Q484.CrystalFull.Letter S) (m^(2*n)))
     (τ : F →ₐ[ℚ] ℂ) (g₂ : I → L) (Y : ∀ i, K i → L) (a : Fin d → Frame K L)
    (A : FrameForms K d) (E : I → EllipticChart K)  :
    let R := smoothR m
    let radius := (R^((b₀:ℝ)+1))⁻¹
    let b := max (b₀+3) (max (dPhys+1) (2*n+66+2) + 1)
    let dBox := max (2*n+75) (b+6)
    let M := manyBoxBasis h u₀ v₀
    ∀
    (ii : L)
    (ζ : F)
    (hM : ∀ i j, ‖M i j‖ ≤ B₁)
    (h₂ :  ∀ i, τ (algebraMap L F (g₂ i)) = (E i).g₂)
    (hY : ∀ i j, τ (algebraMap L F (Y i j)) = (E i).Y ((E i).q i j))
    (hx : ∀ l, A.x (symbolDirections M l) = τ (algebraMap L F (a l).scalar))
    (hz : ∀ i l, A.z i (symbolDirections M l) = τ (algebraMap L F ((a l).z i)))
    (ht : ∀ i l, A.t i (symbolDirections M l) = τ (algebraMap L F ((a l).t i)))
    (hg : ∀ i j l, A.γ i j (symbolDirections M l) =
      τ (algebraMap L F ((a l).alpha i j)) - (E i).ζ ((E i).q i j) * τ (algebraMap L F ((a l).z i)) +
        (E i).q i j * τ (algebraMap L F ((a l).t i)))
    (event : (F ≃ₐ[L] F) → Prop),
    let π := fun g => (curveBoxTransport (manyNodeBoxMatrix (m^(2*n)) h (ρ g)).val (manyNodeBoxMatrix (m^(2*n)) h (ρ g)).isUnit).toEquiv
    let grid := fun y => Q484.FourierCut.gridPoint (torsionEquiv d (m^(2*n)) y)
    ∀
    (ok : (Fin d → ZMod (m^(2*n))) → Prop) (V : (Fin d → ZMod (m^(2*n))) → Values (F:=F) K)
    {Ω : Set (Fin d → ℝ)} {η : ℝ} (hη : 0 < η) (hr : radius ≤ η)
    (badGeom chart : Finset (Fin d → ZMod (m^(2*n))))
    (hbadGeom : badGeom.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod (m^(2*n))))
    (hc : chart.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod (m^(2*n))))
    (hkeep : ∀ y ∉ chart, ok y)
    (hpoint : ∀ y ∉ badGeom, 3 * η ≤ Metric.infDist (grid y) Ωᶜ)
    (hbox : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ω, ∀ j, δ ≤ y j ∧ y j ≤ 1 - δ)
    (hb : generatorBalls (A.manyChart E) Ω η radius ((2:ℝ)^⌈R^2⌉₊))
    (hv : ∀ g, event g → ∀ y, ok y → 3 * η ≤ Metric.infDist (grid (π g y)) Ωᶜ →
      GridManyValues (orbitEmbedding τ g).toRingHom (V y) A E (fun j => (grid (π g y) j : ℂ))),
    let W := fun i => frameManyW g₂ Y (a i)
    let pt := fun y => point (ok y) (V y)
    let J := wideJet (2*n) m
    let cut := ⌈precision 0 m D * R ^ ((dBox+1:ℕ):ℝ)⌉₊
    let degree := ((n₀+1) * (D₀+d₁+2) + 2) * (cut+1)
    let bound := Real.exp (((↑(n₀+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * cut)
    ∀ {Cdel pack C₀ : ℝ},
    WideDyadicOutput (m:=m) τ.toRingHom ζ ii W (fun _ : Fin (2*n) => M)
      (fun y => pt y.toAdd) (b+7) cc ((dPhys+1:ℕ):ℝ) Cdel pack C₀ →
    ∃ (q : ((Fin (2*n) × Fin ⌈Q484.Scales.X m^3⌉₊) × BoundedFrequency d m) → MvPolynomial (Unit × P K) L)
      (bits : ℕ),
    (∀ u, (q u).totalDegree ≤ degree) ∧
    (∀ u (ψ : L →+* ℂ) j, ‖ψ ((q u).coeff j)‖ ≤ bound * Real.exp (F₀ * precision 0 m D) + 2) ∧
    (∀ u j, ∃ a b : ℤ, (2:L)^bits * (q u).coeff j = (a:L) + (b:L)*ii) ∧
    (bits:ℝ) * Real.log 2 ≤ (m:ℝ)*R^(b+7) ∧
    let raw : ((Fin (2*n) × Fin ⌈Q484.Scales.X m^3⌉₊) × BoundedFrequency d m) → Matrix
      (JetIndex d J × Multiplicative (Fin d → ZMod (m^(2*n)))) (JetIndex d J × Multiplicative (Fin d → ZMod (m^(2*n)))) F := fun u : (Fin (2*n) × Fin ⌈Q484.Scales.X m^3⌉₊) × BoundedFrequency d m => productJet J (fun y : Multiplicative (Fin d → ZMod (m^(2*n))) => jetAtPoint (denom K) W q (pt y.toAdd) u)
    CurveShiftInput (F:=F) (D:=JetIndex d J) (I:=Fin d → ZMod (m^(2*n)))
      (S:=(Fin (2*n) × Fin ⌈Q484.Scales.X m^3⌉₊) × BoundedFrequency d m) m exponent cc R raw →
    ManyPairCanonicalData h u₀ v₀ dBox exponent cc b₀ n₀ D₀ d₁ Q₀ F₀ (Unit × P K) m D S₀ ρ event τ ζ := by
  intro R radius b dBox M ii ζ hM h₂ hY hx hz ht hg event π grid ok V Ω η hη hr
    badGeom chart hbadGeom hc hkeep hpoint hbox hb hv W pt J cut degree bound Cdel pack C₀ output
  run_tac
    let ctx ← Lean.getLCtx
    for d in ctx do
      if let some v := d.type.find? (fun e => e.isFVar && !(ctx.contains e.fvarId!)) then
        let mut term := d.type
        let mut parent := term
        for _ in [:200] do
          if term.isApp && (term.appArg! == v || term.appFn! == v) then break
          parent := term
          if term.isApp then
            if term.appArg!.containsFVar v.fvarId! then
              if term.appArg! == v then break
              term := term.appArg!
            else
              if term.appFn! == v then break
              term := term.appFn!
          else if term.isForall || term.isLambda then
            if term.bindingDomain!.containsFVar v.fvarId! then term := term.bindingDomain!
            else term := term.bindingBody!
          else if term.isLet then
            if term.letValue!.containsFVar v.fvarId! then term := term.letValue!
            else term := term.letBody!
          else if term.isMData then term := term.mdataExpr!
          else break
        throwError "bad {d.userName} {v.fvarId!.name} {repr parent.appArg!}"
    let goal ← Lean.Elab.Tactic.getMainTarget
    if let some v := goal.find? (fun e => e.isFVar && !(ctx.contains e.fvarId!)) then
      throwError "bad goal {v.fvarId!.name}"
  have heq : windowPhysicalDegree dBox = dPhys :=
    (chainWindowRates (2*n) b₀ dPhys hdPhys 0 b₀ 0 exponent).2.2.1
  have result := chainWidePhysical (K:=L) (F:=F) (k:=2*n) (m:=m) (J₀:=K) (v:=b₀) (aux:=D) (c:=cc) (C:=Cdel) (pack:=pack) (C₀:=C₀)
      τ.toRingHom ζ ii W (fun _ : Fin (2*n) => M) (fun y => pt y.toAdd) hd hm hrm reg
      (fun _ => hM) n₀ D₀ d₁ hQ hF output
  obtain ⟨q,bits,bad,H,hdeg,hcoeff,hden,hbits,hbad,hH,hH',herr⟩ := result
  refine ⟨q,bits,hdeg,hcoeff,hden,hbits,?_⟩
  intro raw input
  have hr₀ : 0 ≤ radius := by
    have hp := smoothR_pos m
    unfold radius R
    positivity
  have hj := purePairFrame (Ω:=Ω) (B:=(2:ℝ)^⌈R^2⌉₊) (η:=η) (radius:=radius) (n:=n) (m:=m) (β:=Fin ⌈Q484.Scales.X m^3⌉₊) (N:=m^(2*n)) h u₀ v₀ ρ τ g₂ Y a A E h₂ hY hx hz ht hg event ok V hη hr₀ hb hv
    q degree J (bound * Real.exp (F₀ * precision 0 m D) + 2) hdeg hcoeff
  refine fun order slot => ?_
  refine ⟨raw,input,bad,H,hbad,hH,?_,badGeom,chart,ok,hbadGeom,hc,hkeep,
    Ω,η,hpoint,A.manyChart E,hη,hr,hbox,hb,hj,?_⟩
  · rw [heq]
    exact hH'
  intro χ hχ χ' p z hz'
  rw [heq]
  exact herr χ hχ order p z hz'
#print axioms manyPairPhysicalData
end Q484.JointCrystal
