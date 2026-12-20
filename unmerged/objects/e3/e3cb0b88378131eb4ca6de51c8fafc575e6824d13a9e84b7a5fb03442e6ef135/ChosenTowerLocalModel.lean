import Q484.HeightFull.ChosenTowerLocalOrbit
import Q484.HeightFull.ChosenTowerLocalCompat
import Q484.HeightFull.ChosenTowerLocalArch
open Q484.HeightFull Q484.Main WeierstrassCurve.Affine
set_option autoImplicit false
open Q484.Upper
namespace Q484.Signed.Direct
open Q484.Height PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
theorem chosenTowerLocalModel {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [IsUltrametricDist L] [DecidableEq K]
    {I : Type} [LinearOrder I] [Fintype I] (D₀ : WeierstrassCurve K) (M : WeierstrassCurve K) {N : ℕ}
    [M.IsElliptic] [D₀.IsElliptic] (b₀ : D₀.toAffine.Point → K)
    (a1 : D₀.a₁ = 0) (a2 : D₀.a₂ = 0) (a3 : D₀.a₃ = 0)
    (a4 : D₀.a₄ = -M.c₄/48) (a6 : D₀.a₆ = -M.c₆/864)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (g₂ g₃ : K) (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : f g₂ = Λ.g₂) (hf₃ : f g₃ = Λ.g₃)
    (pos : 0 < N) (cop : ¬ p ∣ N) (card : Nat.card {P : D₀.toAffine.Point // N • P = 0} = N^2)
    [NeZero N] {G : Type} [AddCommGroup G] {d₀ : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (ix : Fin d₀ ≃ Col I (PairIndex I)) (lab : killedBy N D₀.toAffine.Point ≃+ ZMod N × ZMod N)
    (root : ZMod N → K) (n : ℕ) (z : MarkParam I (PairIndex I) → L)
    (small : ∀ j, ‖z (.inl j)‖ ≤ ((p:ℝ)^39)⁻¹)
    (R Q : G) (hQ : N • Q = R) (basis : killedBy N G ≃+ TorsionCoords I N)
    (π : I → G →+ D₀.toAffine.Point)
    (perm : Equiv.Perm (Multiplicative (Fin d₀ → ZMod N)))
    (hscalar : ∀ y₀, (columnSplit I N ((perm y₀).toAdd ∘ ix.symm)).1.1 =
      (columnSplit I N (y₀.toAdd ∘ ix.symm)).1.1)
    (a : Multiplicative (Fin d₀ → ZMod N))
    [(M.map g).IsElliptic] (W T : PowerSeries L)
    (disk : AddSubgroup (M.map g).toAffine.Point) (param : parameterDisk p L ≃+ disk)
    (hparam : ∀ q : parameterDisk p L, (param q).val = longGroupPoint (M.map g) W T q.val)
    (s4 : g D₀.a₄ = -(M.map g).c₄/48) (s6 : g D₀.a₆ = -(M.map g).c₆/864) :
    let e := centerRestrict N (gridModelEquiv M.toAffine D₀.toAffine a1 a2 a3 a4 a6)
    let coord := psiManyCoord D₀.toAffine M e b₀
    let inc := rankArchDiskLong D₀.toAffine g (M.map g) a1 a2 a3 s4 s6
    ∀ (law : JetModelSlopeLaw D₀ M e (fun a => coord a 0))
    (hR : ∀ i, inc (π i R) = longGroupPoint (M.map g) W T (z (.inl (.inl (i,0))))),
    let w := perm a
    let β := fun _ : PsiAxis I => lab
    let x₀ := chosenManyGeneratorPoint ix β (fun _ => coord) root w
    let shift := chosenShiftBase x₀ g n z
    let P := fun i : I => chosenManyGeneratorBase β (w.toAdd ∘ ix.symm) (.inl i)
    let point := orbitMarkedPoint (n • Q) basis (a.toAdd ∘ ix.symm)
    let Y := fun i => inc (π i point)
    ∀ (hs : ∀ i, rankArchTorusRow (π i) (disk.comap inc) point =
      QuotientAddGroup.mk' (disk.comap inc) (P i))
    (hnz : ∀ i, rankArchTorusRow (π i) (disk.comap inc) point ≠ 0)
    (h1 : ‖g M.a₁‖ ≤ 1) (h2 : ‖g M.a₂‖ ≤ 1) (h3 : ‖g M.a₃‖ ≤ 1)
    (h4 : ‖g M.a₄‖ ≤ 1) (h6 : ‖g M.a₆‖ ≤ 1)
    (hw : LongWEquation (M.map g) W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField (M.map g) W))
    (hg₂ : g g₂ = (M.map g).c₄/12) (hg₃ : g g₃ = (M.map g).c₆/216)
    (u : ℂ →+ (D₀.toAffine.map f).Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (zeroes : ∀ w, S w = 0 → u w = 0) (onto : Function.Surjective u)
    (values : I → Fin 3 → K) (c t : I → K)
    (vx : ∀ i, values i 0 = markedX (π i point))
    (vy : ∀ i, values i 1 = markedY (π i point))
    (localData : ∀ i, let q := z (.inl (.inl (i,0)))
      ‖q‖ ≤ ((p:ℝ)^6)⁻¹ ∧ q ≠ 0 ∧
      (g (c i))⁻¹ = hValue (longX W⁻¹ T (M.map g).b₂) q / q^2 ∧
      g (t i) = (-2)*hValue (ySeries (longX W⁻¹ T (M.map g).b₂)) q / q^3 ∧
      z (.inr i) = q⁻¹ + hValue (derivative (sigmaLog (longX W⁻¹ T (M.map g).b₂))) q),
    let E := M.map g
    let V := fun i => jetPointMap M g (jetLabelPoint e (P i))
    (∀ i, g (values i 0) = affineCoords E.toAffine (Y i) false + E.b₂/12) →
    (∀ i, g (values i 1) = 2*affineCoords E.toAffine (Y i) true +
      E.a₁*affineCoords E.toAffine (Y i) false + E.a₃) →
    (∀ i, g (values i 2) = g (coord (P i) 0) + shift i 1 - longL E W T (shift i 0) -
      longDiskSlope E (V i) (longGroupPoint E W T (shift i 0))) →
    let x := fun i => g (coord (P i) 1)
    let y := fun i => g (coord (P i) 2)
    let b := fun i => g (coord (P i) 0)
    let X₀ := fun i => initialX (x i) (y i) (b i) (g g₂)
    let Y₀ := fun i => initialY (x i) (y i) (b i) (g g₂)
    let B₀ := fun i => initialB (x i) (y i) (b i) (g g₂)
    (∀ i (j : Fin 3), ![jetShift (X₀ i) (shift i 0) 0,jetShift (Y₀ i) (shift i 0) 0,
      jetShiftB (B₀ i) (shift i 0) (shift i 1) 0] j = g (values i j)) ∧
    (∀ i, ‖g (values i 0)‖ ≤ (p:ℝ)^3 ∧ ‖g (values i 1)‖ ≤ ((p:ℝ)^3)^2 ∧ ‖g (values i 2)‖ ≤ (p:ℝ)^3) ∧
    let row := fun j : PairIndex I => j.val.1
    let col := fun j : PairIndex I => j.val.2
    let y := fun i r => g (values i r)
    ∀ j,
      let a := (g (c (col j)))⁻¹
      let v := g (t (col j))
      let q := z (.inl (.inl (col j,0)))
      let X₀ := y (row j) 0
      let Y₀ := y (row j) 1
      let B := y (row j) 2
      let U := jetShift (initialX X₀ Y₀ B (g g₂)) q 0
      let W₁ := jetShift (initialY X₀ Y₀ B (g g₂)) q 0
      Y₀^2 - 4*X₀^3 + 2*(g g₂/2)*X₀ = v^2 - 4*a^3 + 2*(g g₂/2)*a ∧
      X₀ ≠ a ∧ (X₀-a)^2*(U+X₀+a)=(Y₀-v)^2/4 ∧ (X₀-a)*(W₁+Y₀)=(Y₀-v)*(X₀-U) ∧
      run_tac do dbg_trace "LP_TACTIC 103"
      jetShiftB (initialB X₀ Y₀ B (g g₂)) q 0 0 = B - z (.inr (col j)) - (Y₀-v)/(2*(X₀-a)) := by
  run_tac do dbg_trace "LP_TACTIC 104"
  intro e coord inc law hR w β x₀ shift P point Y hs hnz h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ u aff zeroes onto values c t vx vy localData
  have nz (i : I) : P i ≠ 0 := by
    intro he
    apply hnz i
    run_tac do dbg_trace "LP_TACTIC 108"
    rw [hs i, he, map_zero]
  have nz' (i : I) : π i point ≠ 0 := fun he => hnz i
    run_tac do dbg_trace "LP_TACTIC 110"
    ((rankArchTorusRow_zero (π i) (disk.comap inc) point).mpr (he ▸ (disk.comap inc).zero_mem))
  have base := chosenTowerLocalCompat M D₀.toAffine g a1 a2 a3 a4 a6 s4 s6 b₀ ix lab w nz
  have compat := base.1
  have ex := base.2.1
  run_tac do dbg_trace "LP_TACTIC 114"
  have ey := base.2.2
  have arch := chosenTowerLocalArchTorsion D₀.toAffine f Λ u aff zeroes onto M.toAffine a1 a2 a3 a4 a6 P
    run_tac do dbg_trace "LP_TACTIC 116"
    (fun i => chosenManyGeneratorKilled β (w.toAdd ∘ ix.symm) (.inl i)) nz coord ex ey
  run_tac do dbg_trace "LP_TACTIC 117"
  have arch₁ := chosenTowerLocalArchOrbit D₀.toAffine f Λ u aff zeroes onto (fun i => π i point) nz' values vx vy
  exact chosenTowerLocalOrbit D₀ M e coord law p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃ pos cop card
    ix lab root n z small R Q hQ basis π perm hscalar a W T disk param hparam inc hR hs compat nz ex ey
    h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ arch (D₀.toAffine.map f) u aff
    (by change f D₀.a₁ = 0; rw [a1,map_zero]) (by change f D₀.a₂ = 0; rw [a2,map_zero])
    (by change f D₀.a₃ = 0; rw [a3,map_zero]) values c t arch₁ localData
#print axioms chosenTowerLocalModel
end Q484.Signed.Direct
