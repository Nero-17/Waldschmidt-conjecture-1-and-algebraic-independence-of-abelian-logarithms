import Q484.HeightFull.ChosenTowerActualReal
import Q484.HeightFull.RankArchGeneratedGeom
open Q484.Upper
namespace Q484.Signed.Direct
open Q484.Height PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [DecidableEq k] [DecidableEq K]

theorem chosenTowerActualGeom {I : Type} [LinearOrder I] [Fintype I] (D₀ : WeierstrassCurve k) (M : WeierstrassCurve K) {N : ℕ}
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
    (roots : ZMod N ≃+ killedBy N (Additive Kˣ)) (n : ℕ) (z : MarkParam I (PairIndex I) → L)
    (small : ∀ j, ‖z (.inl j)‖ ≤ ((p:ℝ)^39)⁻¹)
    (R Q : G) (hQ : N • Q = R) (basis : killedBy N G ≃+ TorsionCoords I N)
    (π : I → G →+ B)
    [(M.map g).IsElliptic] (W T : PowerSeries L)
    (disk : AddSubgroup (M.map g).toAffine.Point) (param : parameterDisk p L ≃+ disk)
    (hparam : ∀ q : parameterDisk p L, (param q).val = longGroupPoint (M.map g) W T q.val)
    (inc : B →+ (M.map g).toAffine.Point)
    (hR : ∀ i, inc (π i R) = longGroupPoint (M.map g) W T (z (.inl (.inl (i,0)))))
    (h1 : ‖g M.a₁‖ ≤ 1) (h2 : ‖g M.a₂‖ ≤ 1) (h3 : ‖g M.a₃‖ ≤ 1)
    (h4 : ‖g M.a₄‖ ≤ 1) (h6 : ‖g M.a₆‖ ≤ 1)
    (hw : LongWEquation (M.map g) W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField (M.map g) W))
    (hg₂ : g g₂ = (M.map g).c₄/12) (hg₃ : g g₃ = (M.map g).c₆/216)
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0)
    (c t : I → K)
    (localData : ∀ i, let q := z (.inl (.inl (i,0)))
      ‖q‖ ≤ ((p:ℝ)^6)⁻¹ ∧ q ≠ 0 ∧
      (g (c i))⁻¹ = hValue (longX W⁻¹ T (M.map g).b₂) q / q^2 ∧
      g (t i) = (-2)*hValue (ySeries (longX W⁻¹ T (M.map g).b₂)) q / q^3 ∧
      z (.inr i) = q⁻¹ + hValue (derivative (sigmaLog (longX W⁻¹ T (M.map g).b₂))) q)
    (series : PowerSeries K) (ok : (Fin d₀ → ZMod N) → Prop)
    (vals : (Fin d₀ → ZMod N) → I → Fin 3 → K)
    (actual : PairIndex I → (Fin d₀ → ZMod N) → L)
    (hv : ∀ a, ok a → ∀ j : PairIndex I, actual j a =
      hValue (initialH (longX W⁻¹ T (M.map g).b₂) (g (vals a j.val.1 0)) (g (vals a j.val.1 1))
        (g (vals a j.val.1 2)) (g g₂)) (z (.inl (.inl (j.val.2,0)))))
    (data : ∀ (a w : Multiplicative (Fin d₀ → ZMod N)), ok a.toAdd →
      (columnSplit I N (w.toAdd ∘ ix.symm)).1.1 = (columnSplit I N (a.toAdd ∘ ix.symm)).1.1 →
    let root := fun u => ((roots u).val.toMul : K)
    let values := vals a.toAdd
    let β := fun _ : PsiAxis I => lab
    let x₀ := chosenManyGeneratorPoint ix β (fun _ => coord) root w
    let shift := chosenShiftBase x₀ g n z
    let P := fun i : I => chosenManyGeneratorBase β (w.toAdd ∘ ix.symm) (.inl i)
    let point := orbitMarkedPoint (n • Q) basis (a.toAdd ∘ ix.symm)
    let Y := fun i => inc (π i point)
    (∀ i, rankArchTorusRow (π i) (disk.comap inc) point =
      QuotientAddGroup.mk' (disk.comap inc) (P i)) →
    (∀ i, inc (P i) = jetPointMap M g (jetLabelPoint e (φ (P i)))) ∧
    (∀ i, P i ≠ 0) ∧
    (∀ i, coord (P i) 1 = affineCoords M.toAffine (jetLabelPoint e (φ (P i))) false + M.b₂/12) ∧
    (∀ i, coord (P i) 2 = 2*affineCoords M.toAffine (jetLabelPoint e (φ (P i))) true +
      M.a₁*affineCoords M.toAffine (jetLabelPoint e (φ (P i))) false + M.a₃) ∧
    (∀ i, ∃ z : ℂ, S z ≠ 0 ∧ f (coord (P i) 1) = Λ.weierstrassP z ∧
      f (coord (P i) 2) = Λ.derivWeierstrassP z) ∧
    (∀ i, ∃ w, S w ≠ 0 ∧ f (values i 0) = Λ.weierstrassP w ∧ f (values i 1) = Λ.derivWeierstrassP w) ∧
    let E := M.map g
    let V := fun i => jetPointMap M g (jetLabelPoint e (φ (P i)))
    (∀ i, g (values i 0) = affineCoords E.toAffine (Y i) false + E.b₂/12) ∧
    (∀ i, g (values i 1) = 2*affineCoords E.toAffine (Y i) true +
      E.a₁*affineCoords E.toAffine (Y i) false + E.a₃) ∧
    (∀ i, g (values i 2) = g (coord (P i) 0) + shift i 1 - longL E W T (shift i 0) -
      longDiskSlope E (V i) (longGroupPoint E W T (shift i 0)))) :
    rankArchGeneratedGeom p ix lab coord roots g n z g₂ series c t ok vals (longX W⁻¹ T (M.map g).b₂)
      (disk.comap inc) (fun i a => rankArchTorusRow (π i) (disk.comap inc)
        (orbitMarkedPoint (n • Q) basis (a ∘ ix.symm))) actual := by
  unfold rankArchGeneratedGeom
  intro β root perm hscalar hproj a ha
  obtain ⟨compat,nz,ex,ey,arch,arch₁,hx,hy,hb⟩ := data a (perm a) ha (hscalar a) (hproj a)
  have res := chosenTowerActualReal D₀ M e φ coord law p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃ pos cop card
    ix lab root n z small R Q hQ basis π perm hscalar a W T disk param hparam inc hR
    (hproj a) compat nz ex ey h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ arch D u aff d1 d2 d3
    (vals a.toAdd) c t arch₁ localData hx hy hb
  exact ⟨res.1,res.2.1,hv _ ha,res.2.2⟩
#print axioms chosenTowerActualGeom
end Q484.Signed.Direct
