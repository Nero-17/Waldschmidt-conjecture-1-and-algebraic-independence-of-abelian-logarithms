import Q484.HeightFull.ChosenTowerLocalReal
import Q484.HeightFull.ChosenTowerShiftMove
open Q484.Upper
namespace Q484.Signed.Direct
open Q484.Height PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [DecidableEq k] [DecidableEq K]

theorem chosenTowerActualReal {I : Type} [LinearOrder I] [Fintype I] (D₀ : WeierstrassCurve k) (M : WeierstrassCurve K) {N : ℕ}
    (e : killedBy N M.toAffine.Point ≃+ killedBy N D₀.toAffine.Point)
    {B : Type} [AddCommGroup B] (φ : B ≃+ D₀.toAffine.Point)
    (coord : B → Fin 3 → K) (law : JetModelSlopeLaw D₀ M e (fun a => coord (φ.symm a) 0))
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
    (ix : Fin d₀ ≃ Col I (PairIndex I)) (lab : killedBy N B ≃+ ZMod N × ZMod N)
    (root : ZMod N → K) (n : ℕ) (z : MarkParam I (PairIndex I) → L)
    (small : ∀ j, ‖z (.inl j)‖ ≤ ((p:ℝ)^39)⁻¹)
    (R Q : G) (hQ : N • Q = R) (basis : killedBy N G ≃+ TorsionCoords I N)
    (π : I → G →+ B)
    (perm : Equiv.Perm (Multiplicative (Fin d₀ → ZMod N)))
    (hscalar : ∀ y₀, (columnSplit I N ((perm y₀).toAdd ∘ ix.symm)).1.1 =
      (columnSplit I N (y₀.toAdd ∘ ix.symm)).1.1)
    (a : Multiplicative (Fin d₀ → ZMod N))
    [(M.map g).IsElliptic] (W T : PowerSeries L)
    (disk : AddSubgroup (M.map g).toAffine.Point) (param : parameterDisk p L ≃+ disk)
    (hparam : ∀ q : parameterDisk p L, (param q).val = longGroupPoint (M.map g) W T q.val)
    (inc : B →+ (M.map g).toAffine.Point)
    (hR : ∀ i, inc (π i R) = longGroupPoint (M.map g) W T (z (.inl (.inl (i,0))))) :
    let w := perm a
    let β := fun _ : PsiAxis I => lab
    let x₀ := chosenManyGeneratorPoint ix β (fun _ => coord) root w
    let shift := chosenShiftBase x₀ g n z
    let P := fun i : I => chosenManyGeneratorBase β (w.toAdd ∘ ix.symm) (.inl i)
    let point := orbitMarkedPoint (n • Q) basis (a.toAdd ∘ ix.symm)
    let Y := fun i => inc (π i point)
    ∀ (hs : ∀ i, rankArchTorusRow (π i) (disk.comap inc) point =
      QuotientAddGroup.mk' (disk.comap inc) (P i))
    (compat : ∀ i, inc (P i) = jetPointMap M g (jetLabelPoint e (φ (P i))))
    (nz : ∀ i, P i ≠ 0)
    (ex : ∀ i, coord (P i) 1 = affineCoords M.toAffine (jetLabelPoint e (φ (P i))) false + M.b₂/12)
    (ey : ∀ i, coord (P i) 2 = 2*affineCoords M.toAffine (jetLabelPoint e (φ (P i))) true +
      M.a₁*affineCoords M.toAffine (jetLabelPoint e (φ (P i))) false + M.a₃)
    (h1 : ‖g M.a₁‖ ≤ 1) (h2 : ‖g M.a₂‖ ≤ 1) (h3 : ‖g M.a₃‖ ≤ 1)
    (h4 : ‖g M.a₄‖ ≤ 1) (h6 : ‖g M.a₆‖ ≤ 1)
    (hw : LongWEquation (M.map g) W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField (M.map g) W))
    (hg₂ : g g₂ = (M.map g).c₄/12) (hg₃ : g g₃ = (M.map g).c₆/216)
    (arch : ∀ i, ∃ z : ℂ, S z ≠ 0 ∧ f (coord (P i) 1) = Λ.weierstrassP z ∧
      f (coord (P i) 2) = Λ.derivWeierstrassP z)
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0)
    (values : I → Fin 3 → K) (c t : I → K)
    (arch₁ : ∀ i, ∃ w, S w ≠ 0 ∧ f (values i 0) = Λ.weierstrassP w ∧ f (values i 1) = Λ.derivWeierstrassP w)
    (localData : ∀ i, let q := z (.inl (.inl (i,0)))
      ‖q‖ ≤ ((p:ℝ)^6)⁻¹ ∧ q ≠ 0 ∧
      (g (c i))⁻¹ = hValue (longX W⁻¹ T (M.map g).b₂) q / q^2 ∧
      g (t i) = (-2)*hValue (ySeries (longX W⁻¹ T (M.map g).b₂)) q / q^3 ∧
      z (.inr i) = q⁻¹ + hValue (derivative (sigmaLog (longX W⁻¹ T (M.map g).b₂))) q),
    let E := M.map g
    let V := fun i => jetPointMap M g (jetLabelPoint e (φ (P i)))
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
      jetShiftB (initialB X₀ Y₀ B (g g₂)) q 0 0 = B - z (.inr (col j)) - (Y₀-v)/(2*(X₀-a)) := by
  intro w β x₀ shift P point Y hs compat nz ex ey h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ arch D u aff d1 d2 d3 values c t arch₁ localData E V hx hy hb
  have hbase := chosenTowerLocalBase p cop ix lab coord root g n z small w
  have hq : N • (n • Q) = n • R := by rw [smul_comm, hQ]
  have mv := chosenTowerShiftMove p E W T disk param hparam inc π R (n • Q) n hq ix lab basis perm hscalar a
    (fun i => z (.inl (.inl (i,0)))) shift hs (fun i => (localData i).1)
    (fun i => hbase.1 i 0) hR (fun i => hbase.2.1 i 0)
  let cs := fun a => coord (φ.symm a)
  have ce (i : I) : cs (φ (P i)) = coord (P i) := congrArg coord (φ.symm_apply_apply _)
  have enx (i : I) : φ (P i) ≠ 0 := fun he => nz i (φ.injective (he.trans (map_zero φ).symm))
  have ek (i : I) : N • φ (P i) = 0 := by
    rw [← map_nsmul, show N • P i = 0 from chosenManyGeneratorKilled β (w.toAdd ∘ ix.symm) (.inl i),map_zero]
  have realRow := chosenTowerLocalReal D₀ M e cs law p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃ pos cop card (fun i => φ (P i))
    ek enx (fun i => by rw [ce]; exact ex i) (fun i => by rw [ce]; exact ey i) W T h1 h2 h3 h4 h6
    hw hflow hg₂ hg₃ (fun i => by rw [ce]; exact arch i) D u aff d1 d2 d3 shift values Y hbase.1 c t z arch₁ localData
    (fun i => (mv i).trans (congrArg (fun a => a + longGroupPoint E W T (shift i 0)) (compat i)))
    hx hy (fun i => by rw [ce]; exact hb i)
  exact ⟨fun i j => by simpa only [ce] using realRow.1 i j,realRow.2⟩
#print axioms chosenTowerActualReal
end Q484.Signed.Direct
