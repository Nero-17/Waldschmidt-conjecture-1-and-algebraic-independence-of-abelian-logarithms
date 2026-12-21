import Q484.HeightFull.ChosenTowerActualFirst
import Q484.HeightFull.ChosenTowerActualGeom
open Q484.HeightFull Q484.Main
open Q484.Upper
namespace Q484.Signed.Direct
open Q484.Height PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [DecidableEq k] [DecidableEq K]

theorem chosenTowerActualShort {I : Type} [LinearOrder I] [Fintype I] (D₀ : WeierstrassCurve.Affine K) (M : WeierstrassCurve K) {N : ℕ}
    [M.IsElliptic] [D₀.IsElliptic]
    (a1 : D₀.a₁ = 0) (a2 : D₀.a₂ = 0) (a3 : D₀.a₃ = 0)
    (a4 : D₀.a₄ = -M.c₄/48) (a6 : D₀.a₆ = -M.c₆/864)
    (b₀ : D₀.Point → K)
    (e : killedBy N M.toAffine.Point ≃+ killedBy N D₀.Point)
    (he : e = centerRestrict N (gridModelEquiv M.toAffine D₀ a1 a2 a3 a4 a6))
    {B : Type} [AddCommGroup B] (φ : B ≃+ D₀.Point)
    (coord : B → Fin 3 → K) (law : JetModelSlopeLaw D₀ M e (fun a => coord (φ.symm a) 0))
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (g₂ g₃ : K) (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : f g₂ = Λ.g₂) (hf₃ : f g₃ = Λ.g₃)
    (pos : 0 < N) (cop : ¬ p ∣ N) (card : Nat.card {P : D₀.Point // N • P = 0} = N^2)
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
    (s4 : g D₀.a₄ = -(M.map g).c₄/48) (s6 : g D₀.a₆ = -(M.map g).c₆/864)
    (hi : inc = (rankArchDiskLong D₀ g (M.map g) a1 a2 a3 s4 s6).comp φ.toAddMonoidHom)
    (hc : ∀ t : killedBy N B, coord t.val = psiManyCoord D₀ M e b₀ (φ t.val))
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
    (u₀ : ℂ →+ (D₀.map f).Point)
    (aff₀ : ∀ w, S w ≠ 0 → ∃ he, u₀ w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (zeroes : ∀ w, S w = 0 → u₀ w = 0) (onto : Function.Surjective u₀)
    (nz₀ : ∀ a, ok a → ∀ j : PairIndex I, rankArchTorusRow (π j.val.1) (disk.comap inc)
      (orbitMarkedPoint (n • Q) basis (a ∘ ix.symm)) ≠ 0)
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
  subst e inc
  refine chosenTowerActualGeom D₀ M _ φ coord law p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃ pos cop card
    ix lab roots n z small R Q hQ basis π W T disk param hparam _ hR h1 h2 h3 h4 h6 hw hflow hg₂ hg₃
    D u aff d1 d2 d3 c t localData series ok vals actual hv ?_
  intro a w ha hs root values β x₀ shift P point Y hproj
  obtain ⟨hcompat,hnz,hx,hy,har⟩ := chosenTowerActualFirst M D₀ g a1 a2 a3 a4 a6 s4 s6 b₀ ix φ lab
    f Λ u₀ aff₀ zeroes onto w coord hc (QuotientAddGroup.mk' _) _ (nz₀ _ ha) hproj
  exact ⟨hcompat,hnz,hx,hy,har,data a w ha hs hproj⟩
#print axioms chosenTowerActualShort
end Q484.Signed.Direct
