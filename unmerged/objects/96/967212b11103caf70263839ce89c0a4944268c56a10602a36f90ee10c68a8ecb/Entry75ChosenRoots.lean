import Q484.SingleCrystal.ChainChosenRoots
import Q484.JointCrystal.Entry75BertrandRows
import Q484.SingleCrystal.CurveChartOrders
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Division
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits
open Filter Q484.Mixed Q484.Projection.ProjectiveChart

variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L] 
  [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  [CharZero L] [DecidableEq K] (W W₀ : WeierstrassCurve.Affine K) [W.IsElliptic]
  [Algebra K ℂ] [IsScalarTower K L ℂ]
  (reference : CurvePresentation W₀ L) (moving : CurvePresentation W L)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
  [LocallyOfFiniteType G.hom]

local notation "d₀" => reference.betti
local notation "d₁" => moving.betti
local notation "B" => moving.A.variety
local notation "B₀" => reference.A.variety
local notation "b₀" => reference.b
local notation "b₁" => moving.b

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => moving.betti.basis
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))




open Q484.SingleCrystal Q484.Smooth Q484.Tensor Q484.Compression Q484.MovingCompare Q484.General Q484.Scales
set_option maxHeartbeats 2400000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Q484.Criterion NumberField
open scoped TensorProduct
open Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Arch Q484.Local Q484.HeightFull Q484.AddChange
open scoped NumberField Classical Matrix
attribute [local instance] modeLabelsFintype
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency true
local instance entry75ChosenRootsPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩

attribute [local instance] WindowTorus.group WindowTorus.comm ActionMilneModel.hinc

def entry75ChartGeometry
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : I => B)) (vScheme : G ⟶ (∏ᶜ S))
    (sq : IsPullback u vScheme (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (vScheme ≫ Pi.π S j)]
    (emb : moving.A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion emb]
    (hemb : emb ≫ projection (Fin 3) K = moving.A.variety.hom)
    (pole : PairIndex I → schemePoints B (Over.mk (fieldSpecMap K ℂ)))
    (model : ∀ j, ActionMilneModel (f j) emb (pole j))

    (place : Ideal (𝓞 K)) [place.IsMaximal]
    {Aπ : Type*} [AddCommGroup Aπ] (Dchart : WindowTowerChart Aπ I)
    (βbase : I → Fin 2 → ℂ) (γ₀ : PairIndex I → ℂ)
    (g₂ : I ⊕ (Bool × Fin 2) → K) (Y : ∀ i, (Labels (upperMarks (I := I))) i → K) (imag : K)
    (Csample ε : ℝ) (poleCount recvCount awayCount : ℕ)
    (m N : ℕ → ℕ) [∀ r, NeZero (N r)] : Prop :=
    letI : ∀ j, Mono (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (windowMilneKernel (model j)).1
    letI : ∀ j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (model j).hinc
  (∀ (M : ℕ → IntermediateField K L)
                  (hM : ∀ t, FiniteDimensional K (M t)) (hn : ∀ t, Normal K (M t)),
              letI : ∀ t, FiniteDimensional K (M t) := hM
              letI : ∀ t, Normal K (M t) := hn
              letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
              letI : ∀ t, IsScalarTower ℚ K (M t) := fun t => by infer_instance
              letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
              letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
              ∀ (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
                  (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R),
                  (∀ t, (M t).fixingSubgroup = divStabilizer K L (N t) (towerPoints K (M t) L G (Q t)) ⊓
                    divStabilizer K L (N t) (0 : fieldRows B₀ L) ⊓ divStabilizer K L (N t) (0 : fieldRows B L)) →
                (∀ (β₀ : ∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
                   (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
                   (c : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)),
                (let π := fun j => moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
                 let φ := (schemeFibreEquiv (L := L) f u vScheme sq).trans
                   (fibreChange b₁ (fun j => mapFieldPoints (L := L) (f j)))
                 BettiMatch W W₀ d₀ d₁ G B B₀ (fun t => ↥(M t)) N b₀ b₁
                   (realizedInjection π (fun j => curveTorusInjection L (curve_torus_multiplication K (WindowTorus.waveComult K)) (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc)) (fun j => curve_torus_exact (curve_torus_multiplication K (WindowTorus.waveComult K)) (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) (f j) (windowMilneKernel (model j)).2.1 (windowMilneKernel (model j)).2.2 b₁) φ) (realizedProjection π φ)) β₀ β c →
                ∀ᶠ r in atTop, ChainRootLayer (N r) (β r) (c r)
                    (restrictPoints G (fieldPointArrow K (M r)) R) (Q r)
                    (fun x hdiv basis => ∀ q' : ℕ, 0 < q' →
                    Fintype.card (CurveBoxBlock I)*poleCount*q' ≤ N r ^ 2 →
                    Fintype.card (CurveBoxBlock I)*recvCount*q' ≤ N r ^ 2 →
                    2*q'*Fintype.card I ≤ ⌊((N r):ℝ)^ε⌋₊ → 2*q' ≤ ⌊((N r):ℝ)^ε⌋₊ →
                    ∃ Wref Wmov : WeierstrassCurve.Affine K,
                    ChainNodeReal (Fintype.equivFin (Col I (PairIndex I))) Dchart.chart Dchart.Ω₀ Dchart.Ω₁ βbase γ₀ Dchart.periods g₂ Y imag
                      (restrictPoints G (fieldPointArrow K (M r)) R) x hdiv basis (β₀ r) (β r) Wref Wmov
                      (IsScalarTower.toAlgHom ℚ (M r) ℂ) q' awayCount (smoothR (m r)) Csample (receivingPlaces (M r) place))))

theorem entry75ChosenRoots
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
    (P : I → W.Point)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))

    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ moving.A.variety)
    (u : G ⟶ (∏ᶜ fun _ : I => moving.A.variety)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback u v (fibreBaseArrow I moving.A.variety) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => moving.A.variety) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (hb₀ : letI := weierstrassAction W₀ L
           ∀ (g : L ≃ₐ[K] L) y, reference.b (g • y) = g • reference.b y)
    (hb₁ : letI := weierstrassAction W L
           ∀ (g : L ≃ₐ[K] L) y, moving.b (g • y) = g • moving.b y)
    (emb : moving.A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion emb]
    (hemb : emb ≫ projection (Fin 3) K = moving.A.variety.hom)
    (pole : PairIndex I → schemePoints moving.A.variety (Over.mk (fieldSpecMap K ℂ)))
    (model : ∀ j, ActionMilneModel (f j) emb (pole j))
    (hgA : milneGoodModel moving.A) (hgB : milneGoodModel reference.A)
    (hetA : milneNormalization L moving.A) (hetB : milneNormalization L reference.A)
    (proj : ((fun k => moving.b (mapFieldPoints (u ≫ Pi.π (fun _ : I => moving.A.variety) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint W L (P j))
    (weilA : WindowWeil W L) (weilB : WindowWeil W₀ L)
    (comparison : ∀ l : Nat.Primes, ∀ (x y : killedBy l.val (Point (W.baseChange L))),
      x.val = (periodTower W L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 0 →
      y.val = (periodTower W L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 1 →
      algebraMap L ℂ (((weilA.e l.val l.property.ne_zero x y).val.toMul) : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((-E 0 1 : ℤ) : ℂ) / l.val))
    (D : ∀ l : Nat.Primes, ∀ j : PairIndex I, WindowRigidSection l.val (weierstrassBasePoint W L (P j.val.2))
      ⟨moving.tower P l 0 j.val.2, moving.start P l j.val.2⟩
      (weierstrassKernel_base W L l.val (P j.val.2)) (curveTorusInjection L (curve_torus_multiplication K (WindowTorus.waveComult K)) (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc)) (moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))) (weilA.e l.val l.property.ne_zero))
    (image : (moving.betti.tate.range.FiniteIndex ∧
      ∃ A : ∀ p : Nat.Primes, Mat2 ℚ_[p.val],
        (∀ (p : Nat.Primes) (t : ℚ_[p.val]), A p ≠ t • (1 : Mat2 ℚ_[p.val])) ∧
        ∀ p g, A p * (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (reference.betti.tate g p).val =
          (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (reference.betti.tate g p).val * A p) ∨
      (moving.betti.sameDetTate reference.betti (moving.betti.weilDetOfPerfect reference.betti (weilA.pairings weilB moving.betti reference.betti))).range.FiniteIndex)
    (indep : LinearIndependent ℤ P)
    (bertrand : ∃ H : AddSubgroup (I → Point (W.baseChange L)),
      (∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint W L (P i)) ∈ H) ∧
      (H ≠ ⊤ → ∃ c : I → ℤ, c ≠ 0 ∧ ∀ x ∈ H, ∑ i, c i • x i = 0) ∧
      (letI : TopologicalSpace (Point (W.baseChange L)) := ⊥
       ∃ V : Set (adelicTate I (Point (W.baseChange L))), IsOpen V ∧
         ((adelicKummerMap W L P (moving.tower P) (moving.start P) (moving.step P)).range :
           Set (adelicTate I (Point (W.baseChange L)))) = V ∩ {x | ∀ l n, x.val l n ∈ H}))
    [IsAlgClosure K L]
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)

    {Aπ : Type*} [AddCommGroup Aπ] (Dchart : WindowTowerChart Aπ I)
    (βbase : I → Fin 2 → ℂ) (γ₀ : PairIndex I → ℂ)
    (g₂ : I ⊕ (Bool × Fin 2) → K) (Y : ∀ i, (Labels (upperMarks (I := I))) i → K) (imag : K)

    (ℓ : ℕ) [Fact ℓ.Prime]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(ℓ : ℤ)})]
    (Csample ε : ℝ) (hsample : 0 ≤ Csample) (hε : 0 < ε) (poleCount recvCount awayCount : ℕ)
    (k b : ℕ) (word : FrameWord I (PairIndex I) k)
    (initial : Set ((Fin k → Col I (PairIndex I)) → ℤ))
    (j q : ℕ → ℕ) (pool : ℕ → Finset ℕ) [∀ r, ∀ t : ↥(pool r), Fact t.val.Prime]
    (hk : 2 ≤ k) (hb : 0 < b) :
  let U := Dchart.Ω₀.adjugate
  let V := manyNodeSplitB Dchart.Ω₀ Dchart.Ω₁
  let mark := manyNodeFrameMark βbase γ₀
  let d := (Fintype.card (Col I (PairIndex I)))^k
  let w := tensorPower k (rawFrame U V mark)
  let F := fun r => stageSystem w initial d (level b d) (cutoff b) r (j r)
  let N := fun r => (Q484.Main.sampledIndex (F r) (pool r) (q r))^k
  ∀ [inst : ∀ r, NeZero (N r)] (hdv : ∀ r, ∀ t : ↥(pool r), t.val ∣ N r),
  (∀ᶠ r in atTop, DenseSelectedAt word w initial k ℓ b d r (j r) (q r) (pool r)) →
  Tendsto (fun r => window b r (j r)) atTop atTop →
  (∀ᶠ r in atTop, ∀ l ∈ pool r, window b r (j r) ≤ l) →
  let m := fun r => Q484.Main.sampledIndex (F r) (pool r) (q r)
  entry75ChartGeometry W W₀ reference moving G R f u v sq emb hemb pole model place Dchart βbase γ₀ g₂ Y imag Csample ε poleCount recvCount awayCount m N →
  letI : ∀ j, Mono (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (windowMilneKernel (model j)).1
  letI : ∀ j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (model j).hinc
  chosenWindowNodes W W₀ reference moving G E R f u v sq (WindowTorus.waveComult K)
    (fun j => (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc))
    (fun j => (windowMilneKernel (model j)).2.1) (fun j => (windowMilneKernel (model j)).2.2)
    U V mark k b word initial j q pool hdv := by
  intro U V mark d w F N inst hdv hs hy lower m geometry
  haveI : (Ideal.span {(ℓ : ℤ)}).IsMaximal := intPrime_isMaximal (Fact.out : ℓ.Prime)
  obtain ⟨H,multiple,maps,rowProj,nonCM,complement,relative⟩ :=
    entry75BertrandRows (W := W) (L := L) moving P indep bertrand
  letI : ∀ j, Mono (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (windowMilneKernel (model j)).1
  letI : ∀ j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (model j).hinc
  exact chainChosenRoots W W₀ reference moving G E skew unit P R f u v sq hb₀ hb₁
    (WindowTorus.waveComult K) (fun j => (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc))
    (fun j => (windowMilneKernel (model j)).2.1) (fun j => (windowMilneKernel (model j)).2.2)
    emb hemb (fun j => windowMilneSections (model j)) hgA hgB hetA hetB proj
    (fun l => weilA.e l.val l.property.ne_zero) (fun l => weilA.alt l.val l.property.ne_zero)
    comparison weilA.kernel (fun l j => (D l j).geometry (moving.div l.val l.property.pos))
    (weilA.pairings weilB moving.betti reference.betti) image H indep multiple maps rowProj nonCM
    complement relative Dchart βbase γ₀ g₂ Y imag ball ℓ place Csample ε hsample hε
    poleCount recvCount awayCount k b word initial j q pool hk hb (Fintype.card_pos_iff.mpr ⟨.scalar⟩)
    hdv hs hy lower geometry

#print axioms entry75ChosenRoots
end Q484.JointCrystal
