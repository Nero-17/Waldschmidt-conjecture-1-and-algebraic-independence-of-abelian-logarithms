import Q484.JointCrystal.Entry75JinEntire
import Q484.Katz.Entry76JinRigidBigBound
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Katz
open Q484.JointCrystal Q484.CrystalFull
open Q484.Height Q484.Division
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits
open Filter Q484.Mixed Q484.Projection.ProjectiveChart

open Q484.SingleCrystal Q484.Smooth Q484.Tensor Q484.Compression Q484.MovingCompare Q484.General Q484.Scales
set_option maxHeartbeats 4800000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance entry76JinEntireBigBoundPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
open Q484.Criterion NumberField
open scoped TensorProduct PeriodPair Topology
attribute [local instance] WindowTorus.group WindowTorus.comm
open Q484.HeightFull
attribute [local instance] ActionMilneModel.hinc
open Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Arch Q484.Local Q484.AddChange Q484.FourierCut
attribute [local instance] modeLabelsFintype
open Q484.Height.SigmaPeriods Q484.Curve Q484.Main
attribute [local instance] ActionJinModel.group ActionJinModel.comm
open Q484.HeightGrid Q484.AddSection Q484.AddGraph Q484.HeightComplex
theorem entry76JinEntireBigBound
    {L : Type} [Field L] [CharZero L] [DecidableEq L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
    (liftCurve : WeierstrassCurve L) [liftCurve.IsElliptic] (α : AddMonoid.End liftCurve.toAffine.Point)
    (d b : ℕ) (A : Matrix (Fin 2) (Fin 2) L) (prime : ℕ) [Fact prime.Prime]
    {T₀ : Type} [NontriviallyNormedField T₀] [IsUltrametricDist T₀] [CompleteSpace T₀] [CharZero T₀] [Algebra L T₀] [IsScalarTower ℚ L T₀] [IsAlgClosed T₀]
    (Bp : Matrix (Fin 2) (Fin 2) T₀)
    (det : Bp.det = 1)
    (lift : LiftShortAction liftCurve α A)
    (coeffs : ∀ (σ : L →+* ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℚ),
      C.det ≠ 0 → C * (algebraMap ℚ ℂ).mapMatrix X = σ.mapMatrix A * C →
      A.trace = (((d : ℤ) + 1 - b : ℤ) : L) ∧ A.det = (d : L) ∧
      ∀ n : ℤ, (A - (n : Matrix (Fin 2) (Fin 2) L)).det ≠ 0) :
  ∀ {I K : Type} [IsEmpty I] [LinearOrder I] [Fintype I]
  [Field K] [NumberField K]  [Algebra K L] [IsGalois K L] 
   [Algebra L ℂ] 
  [DecidableEq K] [Algebra K ℂ] [IsScalarTower K L ℂ]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  [Finite (PairIndex I)] [Algebra K T₀] [NormedAlgebra ℚ_[prime] T₀]
    (M : Bool → WeierstrassCurve K) [∀ i, (M i).IsElliptic]
    (integral : ∀ i, ‖algebraMap K T₀ (M i).a₁‖ ≤ 1 ∧ ‖algebraMap K T₀ (M i).a₂‖ ≤ 1 ∧
      ‖algebraMap K T₀ (M i).a₃‖ ≤ 1 ∧ ‖algebraMap K T₀ (M i).a₄‖ ≤ 1 ∧ ‖algebraMap K T₀ (M i).a₆‖ ≤ 1)
    (g₂ g₃ : Bool → K) (eq₂ : ∀ i, g₂ i = (M i).c₄/12) (eq₃ : ∀ i, g₃ i = (M i).c₆/216),
    letI hs : ∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic := fun i => by
      rw [eq₂,eq₃]
      exact entry75ShortElliptic (M i)
    letI hc : ∀ i, (((markedShort (g₂ i) (g₃ i)).baseChange K).baseChange ℂ).IsElliptic := fun i => by
      exact ⟨by
        change IsUnit (((markedShort (g₂ i) (g₃ i)).map (algebraMap K K)).map (algebraMap K ℂ)).Δ
        rw [WeierstrassCurve.map_Δ,WeierstrassCurve.map_Δ]
        exact (((markedShort (g₂ i) (g₃ i)).isUnit_Δ).map _).map _⟩
    ∀
    {jin : ∀ i, ActionJinModel (markedShort (g₂ i) (g₃ i)).a₄ (markedShort (g₂ i) (g₃ i)).a₆}
    (fm : ∀ i, ActionJinClassification (jin i))
    (law : ∀ i, ActionArchLaw (g₂ i) (g₃ i) (jin i))
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (heq : place = markedPlace (algebraMap K T₀))
    (imag : K) (hi : algebraMap K ℂ imag = Complex.I)
    (good : ∀ i, ∃ (B : AbelianVariety K) (j : (jin i).X ≅ B.variety), IsMonHom j.hom ∧ milneGoodModel B),
    ∃ (S₀ : Entry75JinSelection (g₂ false) (g₃ false) L (jin false))
      (S₁ : Entry75JinSelection (g₂ true) (g₃ true) L (jin true)),
  let W := markedShort (g₂ true) (g₃ true)
  let W₀ := markedShort (g₂ false) (g₃ false)
  let reference : CurvePresentation W₀ L :=
    ⟨S₀.M.A,S₀.b,S₀.u,S₀.d.exp,S₀.d.Λ,S₀.d.hexp,S₀.d.hinj,S₀.d.exactness⟩
  let moving : CurvePresentation W L :=
    ⟨S₁.M.A,S₁.b,S₁.u,S₁.d.exp,S₁.d.Λ,S₁.d.hexp,S₁.d.hinj,S₁.d.exactness⟩
  ∀

  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
  [LocallyOfFiniteType G.hom]


    (ε : ℤ) (hu : IsUnit ε)

    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))

    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ moving.A.variety)
    (u : G ⟶ (∏ᶜ fun _ : I => moving.A.variety)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback u v (fibreBaseArrow I moving.A.variety) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => moving.A.variety) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (hetA : milneNormalization L moving.A) (hetB : milneNormalization L reference.A)
    (weilA : WindowWeil W L)
    (weilB : WindowWeil W₀ L)
    (formula : ∀ (l : Nat.Primes) (x y : killedBy l.val (Point (W.baseChange L)))
      (u v : ℤ × ℤ), complexPointEmbedding W L x.val = moving.betti.exp (moving.betti.Λ u / l.val) →
      complexPointEmbedding W L y.val = moving.betti.exp (moving.betti.Λ v / l.val) →
      algebraMap L ℂ (((weilA.e l.val l.property.ne_zero x y).val.toMul) : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((ε * (u.1*v.2-u.2*v.1) : ℤ) : ℂ) / l.val))
    (image : (moving.betti.tate.range.FiniteIndex ∧
      ∃ A : ∀ p : Nat.Primes, Mat2 ℚ_[p.val],
        (∀ (p : Nat.Primes) (t : ℚ_[p.val]), A p ≠ t • (1 : Mat2 ℚ_[p.val])) ∧
        ∀ p g, A p * (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (reference.betti.tate g p).val =
          (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (reference.betti.tate g p).val * A p) ∨
      (moving.betti.sameDetTate reference.betti (moving.betti.weilDetOfPerfect reference.betti ((entry75JinInverse weilA).pairings weilB moving.betti reference.betti))).range.FiniteIndex)
    [IsAlgClosure K L]
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)

    {N : Type} [AddCommGroup N] [Module T₀ N]
    (s : Module.Basis (Fin 2) T₀ N)
    (betti : entry75LongBettiData liftCurve α)
    (s' : Module.Basis (Fin 2) T₀ N)
    (alg : ∀ i j, LinearMap.toMatrix s' s (LinearMap.id : N →ₗ[T₀] N) i j ∈ Set.range (algebraMap L T₀))

    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ),
    ∃ Dchart : WindowTowerChart (S₀.M.A.pointsOver ℂ × S₁.M.A.pointsOver ℂ) I,
    let a : ℤ := 1
    let logs : I → Fin 2 → T₀ := 0
    let heights : PairIndex I → T₀ := 0
    let z : I → ℂ := 0
    let t : I → ℂ := 0
    let γ₀ : PairIndex I → ℂ := 0
    ∀
    (data :
      ∀ (p : MvPolynomial (MarkIndex I (PairIndex I) ⊕ (Fin 2 × Fin 2)) ℚ)
        (anchor : MarkIndex I (PairIndex I) ⊕ Fin 5 → ℕ), anchorValue p anchor ≠ 0 →
        let k := 2 * degreeBound p
        let d := (Fintype.card (Col I (PairIndex I)))^k
        let w := tensorPower k (rawFrame Dchart.Ω₀.adjugate (manyNodeSplitB Dchart.Ω₀ Dchart.Ω₁) (manyNodeFrameMark (twistLiftColumns z t) γ₀))
        let word : FrameWord I (PairIndex I) k := fun _ => .scalar
        let initial := symmetryForms (Col I (PairIndex I)) k
        let b := 100*d*k
        2 ≤ k → 0 < b →
        let l := prime
          ∀ (j q : ℕ → ℕ) (pool : ℕ → Finset ℕ),
            Tendsto (fun r => Q484.Main.stageSize d (level b d r) (j r)) atTop atTop →
            Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop →
            (∀ᶠ r in atTop, DenseSelectedAt word w initial k l b d r (j r) (q r) (pool r)) →
            (∀ᶠ r in atTop, pool r = Q484.Main.primeWindowSet (window b r (j r))) →
            Tendsto (fun r => window b r (j r)) atTop atTop →
            (∀ᶠ r in atTop, ∀ l ∈ pool r, window b r (j r) ≤ l) →
            let F := fun r => stageSystem w initial d (level b d) (cutoff b) r (j r)
            let m := fun r => Q484.Main.sampledIndex (F r) (pool r) (q r)
            let N := fun r => (m r)^k
            PaperScale m (fun r => degree b r (j r)) →
            (∀ᶠ r in atTop, degree b r (j r) ≤ (∏ t ∈ pool r, t) ∧
              Q484.Main.stageSize d (level b d r) (j r) ≤ m r ∧
              m r ≤ 2 * Q484.Main.stageSize d (level b d r) (j r) ∧ ¬ l ∣ m r) →
            ∀ [∀ r, ∀ t : ↥(pool r), Fact t.val.Prime] [∀ r, NeZero (N r)],
            ∀ (hdv : ∀ r, ∀ t : ↥(pool r), t.val ∣ N r),
            ∀ goal : Prop, (∀ (M : ℕ → IntermediateField K L)
              [∀ t, NumberField (M t)] [∀ t, IsGalois K (M t)] [∀ t, FiniteDimensional K (M t)]
              [∀ t, IsScalarTower ℚ K (M t)] (e : ℕ)
              (hd : ∀ t, Module.finrank K (M t) ≤ N t ^ e)
              (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
              (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R)
              (ker : ∀ t, (M t).fixingSubgroup = divStabilizer K L (N t) (towerPoints K (M t) L G (Q t)) ⊓
                divStabilizer K L (N t) (0 : fieldRows reference.A.variety L) ⊓
                divStabilizer K L (N t) (0 : fieldRows moving.A.variety L))
              (D : ℕ) (cost : ℝ) (α β C D₀ r₀ : ℝ) (en nv cap : ℕ),
              0 < β → 0 ≤ C → β+C+3 < D₀ → 0 < D → 0 < α → α < 1/(b:ℝ) → 0 ≤ r₀ → 11 ≤ cap → r₀+1 < β →
              (∀ᶠ r in atTop, prevBits b r (j r) ≤ (m r)^3 →
              ∀ v ∈ equationSpace ℂ (F r), ‖w - v‖ ≤ ((2:ℝ)^((m r / 2)^5))⁻¹ →
              ∀ h : ∀ i, anchor i < (m r)^D,
              ∃ (c : Node I (PairIndex I) ((m r)^D) → Cross I (PairIndex I) ℂ) (c₀ z : Cross I (PairIndex I) T₀),
                let y : Node I (PairIndex I) ((m r)^D) := fun i => ⟨anchor i,h i⟩
                let sub := equationSpace ℂ (F r)
                let form := frameForm (Q484.JointCrystal.coeff p)
                let jet := physicalJet k Dchart.Ω₀.adjugate c (gridValue p) y
                sub ⊓ LinearMap.ker form.toLinearMap < sub →
                ∀ vv : Node I (PairIndex I) ((m r)^D) → FrameTensor I (PairIndex I) k,
                (∀ i, vv i ∈ sub) → (∀ i, form (vv i) = 0) →
                (∀ i, ‖jet i - vv i‖ ≤ ((2:ℝ)^((m r)^4))⁻¹) →
                entry75GuardEstimatesBigBound prime place k en nv cap β C D₀ cost α r₀ (m r) (degree b r (j r)) ↥(M r)
                  (receivingJet p (scaledMarks (a : T₀) logs heights) Bp c₀ z y =
                    Q484.Readout.pureCoordinates k (jetDirection I (PairIndex I) T₀))) → goal) → goal) ,
    ∃ t d' : L, entry75PlainStatement L
      (LinearMap.toMatrix s' s' (entry75TargetColumn s (algebraMap L T₀) A Bp)).transpose t d' := by
  intro I K empty _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ integral g₂ g₃ eq₂ eq₃
  letI hs : ∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic := fun i => by rw [eq₂,eq₃]; exact entry75ShortElliptic (M i)
  letI hc : ∀ i, (((markedShort (g₂ i) (g₃ i)).baseChange K).baseChange ℂ).IsElliptic := fun i => by
    exact ⟨by
      change IsUnit (((markedShort (g₂ i) (g₃ i)).map (algebraMap K K)).map (algebraMap K ℂ)).Δ
      rw [WeierstrassCurve.map_Δ,WeierstrassCurve.map_Δ]
      exact (((markedShort (g₂ i) (g₃ i)).isUnit_Δ).map _).map _⟩
  intro jin fm law lattice uniform place _ _ heq imag hi good
  obtain ⟨S₀,S₁,run⟩ := entry75JinEntire (I:=I) T₀ M integral g₂ g₃ eq₂ eq₃ (D:=L)
    (jin:=jin) fm law lattice uniform prime place heq imag hi 1 (by decide)
  refine ⟨S₀,S₁,?_⟩
  intro W W₀ reference moving G _ _ _ ε hu R S f u v sq _ _ _ _ _ hetA hetB weilA weilB formula image
  intro _ ball N _ _ s betti s' alg Γ planes
  haveI : IsEmpty (PairIndex I) := ⟨fun j => isEmptyElim j.val.1⟩
  obtain ⟨n,_,_,build⟩ := run 0 linearIndependent_empty_type
  let pole := fun j : PairIndex I => restrictPoints S₁.M.A.variety (fieldPointArrow K ℂ)
    ((n : ℤ) • markedGroundMap (u ≫ Pi.π (fun _ : I => S₁.M.A.variety) j.val.2) R)
  let model : ∀ j, ActionMilneModel (f j) S₁.M.e (pole j) := fun j => isEmptyElim j
  obtain ⟨chart,g,Y,z,t,γ₀,Csample,hpos,hground⟩ :=
    build R f u v sq model (Subsingleton.elim _ _) 1 le_rfl (fun i => isEmptyElim i)
  refine ⟨chart,?_⟩
  intro a logs heights
  exact entry76JinRigidBigBound liftCurve α d b A prime Bp det lift coeffs (I:=I) g₂ g₃ (jin:=jin)
    S₀ S₁ good G 1 one_ne_zero ε hu 0 R f u v sq pole model hetA hetB weilA weilB formula image
    ball s betti s' alg a one_ne_zero logs heights planes place chart g Y imag 1 _ _
    ⟨z,t,γ₀,Csample,hpos,hground⟩
#print axioms entry76JinEntireBigBound
end Q484.Katz
