import Q484.HeightFull.Rank61SingleFamily
import Q484.SignedFull.SingleSharedChart
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.Crystal Q484.JointCrystal Q484.Signed.Direct
open Matrix MvPolynomial MarkedArchClassical
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} 
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency true
open Q484.Upper Q484.FourierCut Q484.HeightComplex Q484.HeightGrid.Direct Q484.Signed
open Q484.Division Q484.Curve Q484.Main
open Q484.HeightDisk Q484.Scales Filter
theorem rank83SharedFamily
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (hd : E.degree = 1) (c : Fin E.degree → L) (k : Fin E.degree)
    (hn : c k ≠ 0) (readout : VectorArchReadout e E s c k)
    (g₂ g₃ : L) [(markedShort g₂ g₃).IsElliptic]
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (family : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ;
      ∃ r : VectorArchInput (A:=A) e (markedShort g₂ g₃), ∀ z, r.S z ≠ 0 →
        HasDerivAt (fun w => deriv r.S w / r.S w) (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z) :
    ∃ data : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; MarkedArchClassical E e s (c k) g₂,
    ∀ {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)] [DecidableEq (PairIndex I)]
      [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
      {J : I → Type} [∀ i, Fintype (J i)] {d : ℕ} (e₁ : Fin d ≃ SingleCol I (PairIndex I)),
    ∀ᶠ m : ℕ in atTop, ∀ lvl : ℕ, 1 ≤ lvl → ∀ [NeZero (m^lvl)],
    let N := m^lvl
    let Y := Multiplicative (Fin d → ZMod N)
    ∀ {F B : Type} [Field F] [NumberField F] [Algebra L F] [AddCommGroup B]
      (root : ZMod N ≃+ killedBy N (Additive Fˣ))
      (β : killedBy N B ≃+ ZMod N × ZMod N) (row col : PairIndex I → I),
    ∃ r : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N),
    ∀ {G : Type} [AddCommGroup G]
      (n : ℕ) (R Q : G) (hQ : N • Q = R)
      (basis : killedBy N G ≃+ TorsionCoords I N)

      (base : G →+ (I → B)) (mark : ∀ i, J i → B)
      (coords : ∀ z, (basis z).1 = coordinateKilledBy N I β (torsionProjection N base z)),
    let hn : N • (n • Q) = n • R := (smul_comm N n Q).trans (congrArg (n • ·) hQ)
    let ok := singleNodeRows e₁ (n • R) (n • Q) hn basis β (manyNodeDoubleGood base mark)
    let π := fun i => (Pi.evalAddMonoidHom (fun _ : I => B) i).comp base
    ∃ chart : Finset Y,
      chart.card * (2 * ⌊smoothR m⌋₊^40) ≤ Fintype.card Y ∧
      (∀ y ∉ chart, ok y.toAdd) ∧
      (∀ perm : Equiv.Perm Y, ∃ arch : Finset Y, chart ⊆ arch ∧
        (arch \ chart).card * N^2 ≤ (Fintype.card I + 2) * Fintype.card Y ∧
        arch.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
      ∀ ρ : F →ₐ[ℚ] ℂ,
      let σ := ρ.toRingHom.comp (algebraMap L F)
      letI := σ.toAlgebra
      let U := (twistPeriods (data σ).Λ (data σ).quasi).adjugate
      ∃ hτ : U.det ≠ 0,
      let Ω := canonicalFrame U hτ
      (∀ v : ℤ × ℤ, Ω (v.1,v.2) = ((data σ).Λ v,(data σ).quasi v)) ∧
      U.det = twistTau ∧
      (∀ (β' : killedBy N B ≃+ ZMod N × ZMod N) (t : Y), t ∉ arch →
        let w := ((perm t).toAdd ∘ e₁.symm) ∘ collapseCol
        let w' := chosenBasisChange β β' (r ρ) w
        (∀ i, chosenGeneratorBase β' w' i = chosenGeneratorBase β w i) ∧
        (∀ i, chosenGeneratorBase β' w' i ≠ 0) ∧
        (∀ j, ρ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
          Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
            (2 * Real.pi * Complex.I / (N:ℂ))))) ∧
      ∀ (x : MarkParam I (PairIndex I) → ℂ) (n : ℂ) (hn : n ≠ 0),
      let M := singleMatrix (markedIncrementMatrix row col x n hn Ω U hτ)
      IsUnit M ∧ twistTau • M = singleMatrix (samplePeriodMatrix I (PairIndex I) U) *
        (singleTransport row col F).map (eval₂Hom ρ.toRingHom x)) ∧
      ∀ {K C : Type} [AddCommGroup C]
        [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
        (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
        (hpN : ¬ p ∣ N) (P : B →+ C) (inj : Function.Injective P)
        (D : AddSubgroup C) (param : parameterDisk p K ≃+ D)
        (size : Nat.card {a : C // N • a = 0} = N^2)
        (small : ∀ i, base R i ∈ D.comap P),
      ∃ except : Finset Y, chart ⊆ except ∧
        except.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
        ∀ y ∉ except, ∀ i, rankArchTorusRow (π i) (D.comap P)
          (orbitMarkedPoint (n • Q) basis ((y.toAdd ∘ e₁.symm) ∘ collapseCol)) ≠ 0 := by
  obtain ⟨data,hall⟩ := rank61SingleFamily (E:=E) (e:=e) (s:=s) he hd c k hn readout g₂ g₃ image family
  refine ⟨data,?_⟩
  intro I _ _ _ _ _ _ J _ d e₁
  filter_upwards [rankArchSingleSharedChart (J:=J) e₁] with m recv
  intro lvl hl nz N Y F B _ _ _ _ root β row col
  obtain ⟨r,hr⟩ := hall root β row col
  refine ⟨r,?_⟩
  intro G _ n R Q hQ basis base mark coords hmult ok π
  obtain ⟨chart,half,valid,archs,localRecv⟩ := recv lvl hl n R Q hQ basis β base mark coords
  refine ⟨chart,half,valid,?_,localRecv⟩
  intro perm
  obtain ⟨arch,sub,count,bound,good⟩ := archs perm
  refine ⟨arch,sub,count,bound,?_⟩
  intro ρ σ
  letI := σ.toAlgebra
  obtain ⟨hτ,hv,dt,hw,inc⟩ := hr ρ
  refine ⟨hτ,hv,dt,?_,inc⟩
  intro β' t ht
  obtain ⟨eq,_,tor⟩ := hw e₁ perm β' t
  exact ⟨eq,good β' (r ρ) t ht,tor⟩
#print axioms rank83SharedFamily
end Q484.HeightFull
