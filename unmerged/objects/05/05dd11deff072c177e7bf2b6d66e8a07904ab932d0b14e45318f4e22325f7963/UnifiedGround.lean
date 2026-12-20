import Q484.JointCrystal.Entry75GroundRoots
import Q484.SignedDirection.UnifiedChosen
import Q484.SingleCrystal.CurveTowerOrders
import Q484.SingleCrystal.CurveChosenOrders
import Q484.SingleCrystal.ChainChosenTower
import Q484.JointCrystal.ManyNodeSplitUnit
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Division
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits
open Filter Q484.Mixed Q484.Projection.ProjectiveChart
attribute [local instance] WindowTorus.group WindowTorus.comm

variable {K L : Type}
  [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L] 
  [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  [CharZero L] [DecidableEq K] (Wint : WeierstrassCurve.Affine ℤ) [Module.Finite ℤ (Wint.baseChange ℚ).Point] (W₀ : WeierstrassCurve.Affine K) [(Wint.baseChange K).IsElliptic]

open scoped TensorProduct
local notation "Idx81" => Fin (Module.finrank ℚ (ℚ ⊗[ℤ] WeierstrassCurve.Affine.Point (WeierstrassCurve.baseChange Wint ℚ)))
variable
  [Algebra K ℂ] [IsScalarTower K L ℂ]
  (reference : CurvePresentation W₀ L) (moving : CurvePresentation (Wint.baseChange K) L)

  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
  [LocallyOfFiniteType G.hom]

local notation "d₀" => reference.betti
local notation "d₁" => moving.betti
local notation "B" => moving.A.variety
local notation "B₀" => reference.A.variety
local notation "b₀" => reference.b
local notation "b₁" => moving.b

local notation "El" => Point (WeierstrassCurve.baseChange (Wint.baseChange K) L)
local notation "BaseCoord" => moving.betti.basis
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))




open Q484.SingleCrystal Q484.Smooth Q484.Tensor Q484.Compression Q484.MovingCompare Q484.General Q484.Scales
set_option maxHeartbeats 1800000
local instance towerDirectionPositive : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance curveGroundDirectionPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
open Q484.Criterion NumberField
open scoped TensorProduct
open Q484.Signed Module
local notation "Pts" => BernardiRationalPoints
open Q484.HeightFull
attribute [local instance] ActionMilneModel.hinc colFintype
open scoped Classical

open Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Arch Q484.Local Q484.HeightFull Q484.AddChange
open scoped NumberField Classical Matrix
attribute [local instance] modeLabelsFintype
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency true
open Q484.FourierCut
universe uD uΓ uR uSha
theorem curveGroundDirection (n : ℤ) (hn : n ≠ 0)
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
    (P : Idx81 → (Wint.baseChange K).Point)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))

    {S : PairIndex Idx81 → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : Idx81 => B)) (vScheme : G ⟶ (∏ᶜ S))
    (sq : IsPullback u vScheme (fibreBaseArrow Idx81 B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : Idx81 => B) k)]
    [∀ j, IsMonHom (vScheme ≫ Pi.π S j)]
    (hb₀ : letI := weierstrassAction W₀ L
           ∀ (g : L ≃ₐ[K] L) y, b₀ (g • y) = g • b₀ y)
    (hb₁ : letI := weierstrassAction (Wint.baseChange K) L
           ∀ (g : L ≃ₐ[K] L) y, b₁ (g • y) = g • b₁ y)
    (emb : moving.A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion emb]
    (hemb : emb ≫ projection (Fin 3) K = moving.A.variety.hom)
    (pole : PairIndex Idx81 → schemePoints B (Over.mk (fieldSpecMap K ℂ)))
    (model : ∀ j, ActionMilneModel (f j) emb (pole j))
    (hgA : milneGoodModel moving.A) (hgB : milneGoodModel reference.A)
    (hetA : milneNormalization L moving.A) (hetB : milneNormalization L reference.A)
    (proj : ((fun k => b₁ (mapFieldPoints (u ≫ Pi.π (fun _ : Idx81 => B) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint (Wint.baseChange K) L (P j))
    (weilA : WindowWeil (Wint.baseChange K) L) (weilB : WindowWeil W₀ L)
    (comparison : ∀ l : Nat.Primes, ∀ (x y : killedBy l.val El),
      x.val = (periodTower (Wint.baseChange K) L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 0 →
      y.val = (periodTower (Wint.baseChange K) L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 1 →
      algebraMap L ℂ (((weilA.e l.val l.property.ne_zero x y).val.toMul) : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((-E 0 1 : ℤ) : ℂ) / l.val))
    (D : ∀ l : Nat.Primes, ∀ j : PairIndex Idx81, WindowRigidSection l.val (weierstrassBasePoint (Wint.baseChange K) L (P j.val.2))
      ⟨moving.tower P l 0 j.val.2, moving.start P l j.val.2⟩
      (weierstrassKernel_base (Wint.baseChange K) L l.val (P j.val.2)) (curveTorusInjection L (curve_torus_multiplication K (WindowTorus.comult K)) (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc)) (moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))) (weilA.e l.val l.property.ne_zero))

    (image : (moving.betti.tate.range.FiniteIndex ∧
      ∃ A : ∀ p : Nat.Primes, Mat2 ℚ_[p.val],
        (∀ (p : Nat.Primes) (t : ℚ_[p.val]), A p ≠ t • (1 : Mat2 ℚ_[p.val])) ∧
        ∀ p g, A p * (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (reference.betti.tate g p).val =
          (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (reference.betti.tate g p).val * A p) ∨
      (moving.betti.sameDetTate d₀ (moving.betti.weilDetOfPerfect d₀ (weilA.pairings weilB moving.betti reference.betti))).range.FiniteIndex)
    (mult : ℕ) (hmult : 0 < mult)
    (hP : P = fun i => Q484.Signed.toK Wint K (mult • Q484.Signed.windowBernardiLift (Wint.baseChange ℚ) (windowIntegralEquiv Wint) i))
    (bertrand : ∃ H : AddSubgroup (Idx81 → El),
      (∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint (Wint.baseChange K) L (P i)) ∈ H) ∧
      (H ≠ ⊤ → ∃ c : Idx81 → ℤ, c ≠ 0 ∧ ∀ x ∈ H, ∑ i, c i • x i = 0) ∧
      (letI : TopologicalSpace El := ⊥
                ∃ V : Set (adelicTate Idx81 El), IsOpen V ∧
                  ((adelicKummerMap (Wint.baseChange K) L P (moving.tower P) (moving.start P) (moving.step P)).range : Set (adelicTate Idx81 El)) =
                    V ∩ {x | ∀ l n, x.val l n ∈ H}))
    [IsAlgClosure K L]
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)

    {T₀ : Type} [NontriviallyNormedField T₀] [CharZero T₀] [IsUltrametricDist T₀] [CompleteSpace T₀]
    (prime : ℕ) [Fact prime.Prime] [NormedAlgebra ℚ_[prime] T₀] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (mp : MarkIndex Idx81 (PairIndex Idx81) → T₀) (Bcr : Matrix (Fin 2) (Fin 2) T₀)
    {Aπ : Type*} [AddCommGroup Aπ] (Dchart : WindowTowerChart Aπ Idx81)
    (βbase : Idx81 → Fin 2 → ℂ) (γ₀ : PairIndex Idx81 → ℂ)
    (g₂ : Idx81 ⊕ (Bool × Fin 2) → K) (Y : ∀ i, (Labels (upperMarks (I := Idx81))) i → K) (imag : K)
    (Csample ε : ℝ) (hsample : 0 ≤ Csample) (hε : 0 < ε) (poleCount recvCount awayCount : ℕ)
    {F₀ : Type} [Field F₀] [CharZero F₀] [Algebra F₀ T₀] [Algebra.IsAlgebraic ℚ F₀] [IsScalarTower ℚ F₀ T₀]
    {N : Type} [AddCommGroup N] [Module T₀ N]
    {s : Basis (Fin 2) T₀ N} {v : N →ₗ[T₀] N}
    (A : Matrix (Fin 2) (Fin 2) F₀) (a : ℤ)
    (det : Bcr.det = 1)
    (inter : A.map (algebraMap F₀ T₀) * Bcr = Bcr * (LinearMap.toMatrix s s v).transpose)
    (ht : A.trace = (a : F₀)) (hd : A.det = (prime : F₀))
    (t : Idx81 → T₀)
    [AddGroup.FG (Wint.map (Int.castRingHom ℚ)).Point] (hW : Wint.Δ ≠ 0)
    (addition : rankAdditionSource) (localLog : rankLongSource)
    (lattice : ∀ g₂ g₃ : ℂ, g₂^3 - 27*g₃^2 ≠ 0 → ∃ L : PeriodPair, L.g₂ = g₂ ∧ L.g₃ = g₃)
    (sigma : rankSigmaSource)
    (logUnit : T₀ˣ →* Multiplicative T₀) (hg : NormalizedLog prime (RingHom.id T₀) logUnit)
    (hdiv : (standardWindowBernardi Wint ⟨prime,Fact.out⟩ hW addition localLog lattice sigma T₀ logUnit hg).bound ∣ mult)
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)


    (hmp : mp = scaledMarks (n : T₀)
      (fun i j => if j = 0 then (standardWindowBernardi Wint ⟨prime,Fact.out⟩ hW addition localLog lattice sigma T₀ logUnit hg).Q (mult • (actualWindowBasis (Wint.baseChange ℚ) (Equiv.refl _)) i) else t i) (fun j : PairIndex Idx81 =>
        let x := mult • windowBernardiLift (Wint.baseChange ℚ) (windowIntegralEquiv Wint) j.val.1
        let y := mult • windowBernardiLift (Wint.baseChange ℚ) (windowIntegralEquiv Wint) j.val.2
        let den := fun z : Pts Wint => (Nat.sqrt (bernardiX z).den : T₀)
        bernardiUpperLog logUnit
          (den (x+y)*(standardWindowBernardi Wint ⟨prime,Fact.out⟩ hW addition localLog lattice sigma T₀ logUnit hg).sigma x*(standardWindowBernardi Wint ⟨prime,Fact.out⟩ hW addition localLog lattice sigma T₀ logUnit hg).sigma y/(den x*den y*(standardWindowBernardi Wint ⟨prime,Fact.out⟩ hW addition localLog lattice sigma T₀ logUnit hg).sigma (x+y))) + t j.val.1 * (standardWindowBernardi Wint ⟨prime,Fact.out⟩ hW addition localLog lattice sigma T₀ logUnit hg).Q (windowBernardiIncl (Wint.baseChange ℚ) (windowIntegralEquiv Wint) y)))
    (ground : entry75GroundData (Wint.baseChange K) W₀ reference moving G R f u vScheme sq emb hemb pole model place Dchart βbase γ₀ g₂ Y imag prime Csample poleCount recvCount awayCount)
    (data :
      ∀ (p : MvPolynomial (MarkIndex Idx81 (PairIndex Idx81) ⊕ (Fin 2 × Fin 2)) ℚ)
        (anchor : MarkIndex Idx81 (PairIndex Idx81) ⊕ Fin 5 → ℕ), anchorValue p anchor ≠ 0 →
        let k := 2 * degreeBound p
        let d := (Fintype.card (Col Idx81 (PairIndex Idx81)))^k
        let w := tensorPower k (rawFrame Dchart.Ω₀.adjugate (manyNodeSplitB Dchart.Ω₀ Dchart.Ω₁) (manyNodeFrameMark βbase γ₀))
        let word : FrameWord Idx81 (PairIndex Idx81) k := fun _ => .scalar
        let initial := symmetryForms (Col Idx81 (PairIndex Idx81)) k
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
            ∃ (D : ℕ) (cost : ℝ) (α β C D₀ : ℝ) (ef ep en nv cap : ℕ),
              0 < β ∧ 0 ≤ C ∧ β+C+3 < D₀ ∧ 0 < D ∧ 0 < α ∧ α < 1/(b:ℝ) ∧ ∀ᶠ r in atTop,
              prevBits b r (j r) ≤ (m r)^3 →
              ∀ v ∈ equationSpace ℂ (F r), ‖w - v‖ ≤ ((2:ℝ)^((m r / 2)^5))⁻¹ →
              ∀ h : ∀ i, anchor i < (m r)^D,
              ∃ (c : Node Idx81 (PairIndex Idx81) ((m r)^D) → Cross Idx81 (PairIndex Idx81) ℂ) (c₀ z : Cross Idx81 (PairIndex Idx81) T₀),
                WindowDyadicRows prime place k ef ep en nv cap β C D₀ cost
                  (upperQ α (m r) (degree b r (j r)))
              p mp Bcr Dchart.Ω₀.adjugate (F r) (m r) (fun i => ⟨anchor i,h i⟩) c c₀ z)
    (dual : Type uD) [AddCommGroup dual] [Module (PowerSeries ℤ_[prime]) dual]
    (col : Fin 2 → dual →ₗ[PowerSeries ℤ_[prime]] PowerSeries ℤ_[prime])
    {Γ₁ : Type uΓ} {coeffs : Type uR} {target : Type*} [Group Γ₁] [TopologicalSpace Γ₁] [AddCommGroup coeffs]
    [DistribMulAction Γ₁ coeffs] [TopologicalSpace coeffs] [IsTopologicalAddGroup coeffs]
    [AddCommGroup target] (away : AddSubgroup (Γ₁ → coeffs)) (locInf : (Γ₁ → coeffs) → target)
    (hloc : ∀ a b, a ∈ signedCocycles Γ₁ coeffs → b ∈ signedCocycles Γ₁ coeffs →
      locInf (a + b) = locInf a + locInf b)
    (tate : dual →+ target →+ AddCircle (1 : ℚ))
    (hz : ∀ m, locInf (signedCoboundary Γ₁ coeffs m) = 0)
    (σ : ∀ i, ↥(selmerSignedGroup away locInf tate (col i) hloc) ≃+
      ↥(selmerSignedGroup away locInf tate (col i) hloc))
    [∀ i, Module (PowerSeries ℤ_[prime]) (KummerChar (selmerSignedGroup away locInf tate (col i) hloc))]
    (ξ : Fin 2 → PowerSeries ℤ_[prime]) (Sha : Type uSha) [Nonempty Sha]
    (hp : 2 < prime) (ha : (prime : ℤ) ∣ a)
    [Module (PowerSeries ℤ_[prime]) (KummerChar (selmerStrictGroup away locInf hloc))]
    (perfect : Function.Surjective tate) (hr : 0 < (Module.finrank ℤ (Wint.baseChange ℚ).Point)) 
    [IsAlgClosed T₀]
    (run : signedRowDirectionFrob (Wint.baseChange ℚ) prime a dual col away locInf hloc tate hz σ ξ Sha hp ha perfect hr) :
    let chosen := standardWindowBernardi Wint ⟨prime,Fact.out⟩ hW addition localLog lattice sigma T₀ logUnit hg
    signedRowDirectionAt (Wint.baseChange ℚ) prime a dual col away locInf hloc tate hz σ ξ Sha hp ha perfect hr (F₀:=F₀) s v
      (algebraMap ℚ_[prime] T₀) chosen.Q chosen.T chosen.hs := by

  have hu : Dchart.Ω₀.adjugate.det ≠ 0 := by simpa [Matrix.det_adjugate,Dchart.h₀] using tau_ne
  have hv := manyNodeSplitB_det Dchart.Ω₀ Dchart.Ω₁ Dchart.h₀ Dchart.h₁
  refine curveChosenDirection (s:=s) (v:=v) Wint W₀ reference moving G n hn E skew unit P R f u vScheme sq hb₀ hb₁
    emb hemb pole model hgA hgB hetA hetB proj weilA weilB comparison D image mult hmult hP bertrand ball
    prime place mp Bcr Dchart.Ω₀.adjugate (manyNodeSplitB Dchart.Ω₀ Dchart.Ω₁) (manyNodeFrameMark βbase γ₀)
    A a det inter ht hd t hW addition localLog lattice sigma logUnit hg hdiv planes hmp hu hv ?_
    dual col away locInf hloc tate hz σ ξ Sha hp ha perfect hr run
  letI : ∀ j, Mono (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (windowMilneKernel (model j)).1
  letI : ∀ j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (model j).hinc
  haveI : (Ideal.span {(prime : ℤ)}).IsMaximal := intPrime_isMaximal (Fact.out : prime.Prime)
  have hind : LinearIndependent ℤ P := by
    rw [hP]
    exact Q484.Signed.windowBernardiToKIndependent (Wint.baseChange ℚ) (windowIntegralEquiv Wint) K mult hmult
  intro p anchor nz k d' w word initial b' hk hb l jr q pool hsize hdegree hsel heq hlim hlo F m N'
  intro hscale hbound _ _ hdv
  refine ⟨?_,data p anchor nz hk hb jr q pool hsize hdegree hsel heq hlim hlo hscale hbound hdv⟩
  refine entry75ChosenRoots (Wint.baseChange K) W₀ reference moving G E skew unit P R f u vScheme sq hb₀ hb₁
      emb hemb pole model hgA hgB hetA hetB proj weilA weilB comparison D image hind bertrand ball
      Dchart βbase γ₀ g₂ Y imag prime place Csample ε hsample hε poleCount recvCount awayCount
      k b' word initial jr q pool hk hb hdv hsel hlim hlo ?_
  apply entry75GroundRoots (Wint.baseChange K) W₀ reference moving G R f u vScheme sq emb hemb pole model place
      Dchart βbase γ₀ g₂ Y imag prime Csample ε poleCount recvCount awayCount ground m N'
  filter_upwards [hbound] with r hr'
  exact fun hdiv => hr'.2.2.2 ((Fact.out : prime.Prime).dvd_of_dvd_pow hdiv)

#print axioms curveGroundDirection
end Q484.JointCrystal
