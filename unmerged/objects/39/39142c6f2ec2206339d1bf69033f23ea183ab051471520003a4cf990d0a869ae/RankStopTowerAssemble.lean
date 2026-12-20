import Q484.HeightFull.RankStopTowerProj
import Q484.HeightFull.RankArchGeneratedSample
import Q484.HeightFull.ChosenTowerLocalInvariant
import Q484.HeightFull.ChosenTowerLocalAssemble
open Q484.Upper Q484.Height
open scoped Classical
namespace Q484.Signed.Direct
open Q484.HeightDisk MvPolynomial Q484.Crystal Q484.CrystalFull Q484.HeightGrid
open Q484.Readout Q484.Height.MarkedProjection Q484.Division Q484.Local
open NumberField IsDedekindDomain Filter Q484.Scales
open scoped NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4800000
theorem rankStopTowerAssemble {I F B K : Type} [LinearOrder I] [Fintype I] [Field F] [CharZero F]
    [AddCommGroup B] [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    {d N : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (e : Fin d ≃ Col I (PairIndex I))
    (lab : killedBy N B ≃+ ZMod N × ZMod N) (coordinates : B → Fin 3 → F)
    (roots : ZMod N ≃+ killedBy N (Additive Fˣ))
    (σ : F →+* K) (n : ℕ) (z : MarkParam I (PairIndex I) → K)
    (g : F) (series : PowerSeries F) (c t : I → F)
    (ok : (Fin d → ZMod N) → Prop)
    (values : (Fin d → ZMod N) → I → Fin 3 → F)
    (tor : (Fin d → ZMod N) → PairIndex I → Bool → F)
    (D : PowerSeries K) (hs : PowerSeries.map σ series = scalarSeries D)
    (hN : ¬ p ∣ N) (hz : ∀ j, ‖z (.inl j)‖ ≤ ((p:ℝ)^39)⁻¹) :
    let β := fun _ : PsiAxis I => lab
    let coord := fun _ : PsiAxis I => coordinates
    let B₀ := fun _ : PsiAxis I => B
    let root := fun a => ((roots a).val.toMul : F)
    let g₂ := fun _ : PsiAxis I => g
    let S := fun _ : I => series
    ∀ {G E C : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup C]
    (R Q : G) (hQ : N • Q = R) (basis : killedBy N G ≃+ TorsionCoords I N)
    (P : B →+ C) (inj : Function.Injective P) (D₀ : AddSubgroup C)
    (param : parameterDisk p K ≃+ D₀) (size : Nat.card {a : C // N • a = 0} = N^2)
    (π : I → G →+ B)
    (ht : ∀ (a : TorsionCoords I N) (i : I), π i (basis.symm a).val = (lab.symm (a.1 i)).val)
    (small : ∀ i, π i R ∈ D₀.comap P) (hcard : 4 < N * N),
    let U := AddSubgroup.zmultiples Q ⊔ killedBy N G
    let H := D₀.comap P
    let proj := fun i => rankArchTorusRow (π i) H
    let point := fun x => (⟨orbitMarkedPoint (n • Q) basis x,rankArchOrbitMem n Q basis x⟩ : U)
    ∀ (r₀ : U) (hr₀ : r₀.val = R) (h : I → U →+ E)
    (zero : ∀ i (x : U), N • x = 0 → π i x.val = 0 → h i x = 0)
    (W : PairIndex I → E → K) (rho : PairIndex I → G → F)
    (gamma : PairIndex I → K) (hg : ∀ j, ‖gamma j‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1))),
    let valH := fun (j : PairIndex I) (u : U) => W j (h j.val.1 u)
    ∀ (laws : ∀ j : PairIndex I,
      (∀ u : U, proj j.val.1 u.val ≠ 0 → σ (rho j u.val) / valH j u ≠ 0) ∧
      (∀ u t : U, proj j.val.1 u.val ≠ 0 → proj j.val.1 t.val ≠ 0 → proj j.val.1 (u+t).val ≠ 0 →
        σ (rho j (u+t).val) / valH j (u+t) = σ (rho j u.val) / valH j u * (σ (rho j t.val) / valH j t)) ∧
      ∃ u : U, proj j.val.1 u.val ≠ 0 ∧ σ (rho j (R+u.val)) / valH j (r₀+u) =
        NormedSpace.exp (gamma j) * (σ (rho j u.val) / valH j u))
    (axis : ∀ b j a, a ∈ U → rho j (a+(basis.symm (0,b)).val) = rho j a * ((roots (b j)).val.toMul : F))
    (hgamma : ∀ j, z (.inl (.inr j)) = gamma j)
    (nz : ∀ y₀ : Multiplicative (Fin d → ZMod N), ok y₀.toAdd → ∀ j : PairIndex I,
      proj j.val.1 (orbitMarkedPoint (n • Q) basis (y₀.toAdd ∘ e.symm)) ≠ 0),
    (∀ a j s, tor a j s = let y := rho j (orbitMarkedPoint (n • Q) basis (a ∘ e.symm))
      if s then y else y⁻¹) →
    (∀ shift : Equiv.Perm (Multiplicative (Fin d → ZMod N)),
    (∀ y₀, (columnSplit I N ((shift y₀).toAdd ∘ e.symm)).1.1 =
      (columnSplit I N (y₀.toAdd ∘ e.symm)).1.1) →
    (∀ y₀ i, proj i (orbitMarkedPoint (n • Q) basis (y₀.toAdd ∘ e.symm)) =
      QuotientAddGroup.mk' H (chosenManyGeneratorBase β ((shift y₀).toAdd ∘ e.symm) (.inl i))) →
    (∀ (y₀ : Multiplicative (Fin d → ZMod N)), ok y₀.toAdd →
    let w := shift y₀
    let u := values y₀.toAdd
    let V := fun j => valH j (point (y₀.toAdd ∘ e.symm))
    let x := chosenManyGeneratorPoint e β (fun _ => coordinates) root w
    let P := fun i : I => chosenManyGeneratorBase β (w.toAdd ∘ e.symm) (.inl i)
    let X := fun i => initialX (σ (coordinates (P i) 1)) (σ (coordinates (P i) 2)) (σ (coordinates (P i) 0)) (σ g)
    let Y := fun i => initialY (σ (coordinates (P i) 1)) (σ (coordinates (P i) 2)) (σ (coordinates (P i) 0)) (σ g)
    let b := fun i => initialB (σ (coordinates (P i) 1)) (σ (coordinates (P i) 2)) (σ (coordinates (P i) 0)) (σ g)
    let row := fun j : PairIndex I => j.val.1
    let col := fun j : PairIndex I => j.val.2
    let y := fun i r => σ (u i r)
    (∀ i r, let s := chosenShiftBase x σ n z i
      ![jetShift (X i) (s 0) 0,jetShift (Y i) (s 0) 0,jetShiftB (b i) (s 0) (s 1) 0] r = y i r) ∧
    (∀ i, ‖y i 0‖ ≤ (p:ℝ)^3 ∧ ‖y i 1‖ ≤ ((p:ℝ)^3)^2 ∧ ‖y i 2‖ ≤ (p:ℝ)^3) ∧
    (∀ j, V j = hValue (initialH D (y (row j) 0) (y (row j) 1) (y (row j) 2) (σ g))
      (z (.inl (.inl (col j,0))))) ∧
    (∀ j,
      let a := (σ (c (col j)))⁻¹
      let v := σ (t (col j))
      let q := z (.inl (.inl (col j,0)))
      let X := y (row j) 0
      let Y := y (row j) 1
      let B := y (row j) 2
      let U := jetShift (initialX X Y B (σ g)) q 0
      let W := jetShift (initialY X Y B (σ g)) q 0
      Y^2 - 4*X^3 + 2*(σ g/2)*X = v^2 - 4*a^3 + 2*(σ g/2)*a ∧
      X ≠ a ∧ (X-a)^2*(U+X+a)=(Y-v)^2/4 ∧ (X-a)*(W+Y)=(Y-v)*(X-U) ∧
      jetShiftB (initialB X Y B (σ g)) q 0 0 = B - z (.inr (col j)) - (Y-v)/(2*(X-a))))) →
    chosenTowerLocal p e lab coordinates roots σ n z g series c t ok values tor := by
  intro β coord B₀ root g₂ S G E C _ _ _ R Q hQ basis P inj D₀ param size π ht small hcard
  intro U H proj point r₀ hr₀ h zero W rho gamma hg valH laws axis hgamma nz htor geom
  obtain ⟨r,q,hr,_,eq,ht',hinj,hR,horbit,rr,hrr⟩ :=
    rankStopTowerProj p hN n R Q hQ basis lab P inj D₀ param size π ht small
  have er : r = r₀ := Subtype.ext (hr.trans hr₀.symm)
  subst r
  let basisU := rankArchTorusBasis U (show killedBy N G ≤ U from le_sup_right) basis
  have ho (x) : orbitMarkedPoint q basisU x = point x := Subtype.ext (horbit x)
  refine chosenTowerLocalAssemble p e lab coordinates roots σ n z g series c t ok values tor D hs hN hz
    gamma hg r₀ q eq basisU (fun i => (proj i).comp U.subtype)
    (fun _ => QuotientAddGroup.mk' H) ht' (fun _ => hinj) hcard hR
    (fun j u => rho j u.val) valH ?_ (fun b j a => axis b j a.val a.property)
    (fun b j a _ => chosenTowerLocalInvariant U le_sup_right basis lab π ht h zero W b j a)
    rr hrr hgamma ?_ ?_ ?_
  · intro j
    obtain ⟨na,mul,u,hu,hu'⟩ := laws j
    refine ⟨na,mul,u,hu,?_⟩
    rw [← hr₀] at hu'
    exact hu'
  · intro y hy j
    rw [ho]
    exact nz y hy j
  · intro a j s
    rw [ho]
    exact htor a j s
  · intro shift scal sh y hy
    rw [ho]
    apply geom shift scal _ y hy
    intro a i
    have ha := sh a i
    rw [ho] at ha
    exact ha
#print axioms rankStopTowerAssemble
end Q484.Signed.Direct

