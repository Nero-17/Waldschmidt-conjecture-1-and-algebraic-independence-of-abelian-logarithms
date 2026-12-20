import Q484.SingleCrystal.CurveChosenShort
import Q484.SignedOrders.RowAt
import Q484.SingleCrystal.WindowDyadicRows
import Q484.SingleCrystal.CurveShortWeil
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
local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance curveChosenOrdersPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
open Q484.Criterion NumberField
open scoped TensorProduct
open Q484.Signed Module
local notation "Pts" => BernardiRationalPoints
open Q484.HeightFull
attribute [local instance] ActionMilneModel.hinc colFintype
open scoped Classical

universe uD uΓ uR uSha
theorem curveChosenOrders (n : ℤ) (hn : n ≠ 0)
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
    (U V : Matrix (Fin 2) (Fin 2) ℂ) (mark : MarkIndex Idx81 (PairIndex Idx81) → ℂ)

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
    (hu : U.det ≠ 0) (hv : V.det = 1)
    (data :
      ∀ (p : MvPolynomial (MarkIndex Idx81 (PairIndex Idx81) ⊕ (Fin 2 × Fin 2)) ℚ)
        (anchor : MarkIndex Idx81 (PairIndex Idx81) ⊕ Fin 5 → ℕ), anchorValue p anchor ≠ 0 →
        let k := 2 * degreeBound p
        let d := (Fintype.card (Col Idx81 (PairIndex Idx81)))^k
        let w := tensorPower k (rawFrame U V mark)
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
            letI : ∀ j, Mono (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (windowMilneKernel (model j)).1
            letI : ∀ j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (model j).hinc
            chosenWindowNodes (Wint.baseChange K) W₀ reference moving G E R f u vScheme sq (WindowTorus.comult K) (fun j => (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc)) (fun j => (windowMilneKernel (model j)).2.1) (fun j => (windowMilneKernel (model j)).2.2) U V mark k b word initial j q pool hdv ∧
            ∃ (D : ℕ) (cost : ℝ) (α β C D₀ : ℝ) (ef ep en nv cap : ℕ),
              0 < β ∧ 0 ≤ C ∧ β+C+3 < D₀ ∧ 0 < D ∧ 0 < α ∧ α < 1/(b:ℝ) ∧ ∀ᶠ r in atTop,
              prevBits b r (j r) ≤ (m r)^3 →
              ∀ v ∈ equationSpace ℂ (F r), ‖w - v‖ ≤ ((2:ℝ)^((m r / 2)^5))⁻¹ →
              ∀ h : ∀ i, anchor i < (m r)^D,
              ∃ (c : Node Idx81 (PairIndex Idx81) ((m r)^D) → Cross Idx81 (PairIndex Idx81) ℂ) (c₀ z : Cross Idx81 (PairIndex Idx81) T₀),
                WindowDyadicRows prime place k ef ep en nv cap β C D₀ cost
                  (upperQ α (m r) (degree b r (j r)))
              p mp Bcr U (F r) (m r) (fun i => ⟨anchor i,h i⟩) c c₀ z)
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
    (run : signedRowOrdersFrob (Wint.baseChange ℚ) prime a dual col away locInf hloc tate hz σ ξ Sha hp ha perfect hr) :
    let chosen := standardWindowBernardi Wint ⟨prime,Fact.out⟩ hW addition localLog lattice sigma T₀ logUnit hg
    signedRowAt (Wint.baseChange ℚ) prime a dual col away locInf hloc tate hz σ ξ Sha hp ha perfect hr (F₀:=F₀) s v
      (algebraMap ℚ_[prime] T₀) chosen.Q chosen.T chosen.hs := by
  intro chosen
  refine signedRowOrdersFrob.atMark (F₀:=F₀) (Wint.baseChange ℚ) prime a dual col away locInf hloc tate hz σ ξ Sha hp ha perfect hr
    s v (algebraMap ℚ_[prime] T₀) chosen.Q chosen.T chosen.hs run ?_
  let vRow := (LinearMap.toMatrix s s).symm (LinearMap.toMatrix s s v).transpose
  have hrow : LinearMap.toMatrix s s vRow = (LinearMap.toMatrix s s v).transpose :=
    (LinearMap.toMatrix s s).apply_symm_apply _
  refine ⟨vRow, hrow, ?_⟩
  have hI : A.map (algebraMap F₀ T₀) * Bcr = Bcr * LinearMap.toMatrix s s vRow := by
    rw [hrow, inter]
  letI : ∀ j, Mono (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (windowMilneKernel (model j)).1
  letI : ∀ j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc) := fun j => (model j).hinc
  refine SignedMarking.of_curve_chosen_short (I:=Idx81) (s:=s) (v:=vRow) Wint W₀ reference moving G n hn E skew unit P R f u vScheme sq hb₀ hb₁
    (fun j => (show Q484.Mixed.schemeTorus K Unit ⟶ S j from (model j).inc)) (fun j => (windowMilneKernel (model j)).2.1)
    (fun j => (windowMilneKernel (model j)).2.2) emb hemb (fun j => windowMilneSections (model j))
    hgA hgB hetA hetB proj
    (fun l => weilA.e l.val l.property.ne_zero) (fun l => weilA.alt l.val l.property.ne_zero)
    comparison weilA.kernel (fun l j => (D l j).geometry (moving.div l.val l.property.pos))
    (weilA.pairings weilB moving.betti reference.betti) image (Equiv.refl _) mult hmult hP bertrand ball
    prime place mp Bcr U V mark A a det hI ht hd t hW addition localLog lattice sigma logUnit hg hdiv planes hmp hu hv ?_

  dsimp only
  intro p anchor ha hk hb j q pool ht hdeg sel he hw lower scale bounds instP instN hdv
  let res := data p anchor ha hk hb j q pool ht hdeg sel he hw lower scale bounds hdv
  refine ⟨res.1, ?_⟩
  apply Exists.imp _ res.2
  intro D
  intro h
  refine Exists.imp (fun cost h => ?_) h
  refine Exists.imp (fun α h => ?_) h
  refine Exists.imp (fun β h => ?_) h
  refine Exists.imp (fun C h => ?_) h
  refine Exists.imp (fun D₀ h => ?_) h
  refine Exists.imp (fun ef h => ?_) h
  refine Exists.imp (fun ep h => ?_) h
  refine Exists.imp (fun en h => ?_) h
  refine Exists.imp (fun nv h => ?_) h
  refine Exists.imp (fun cap h => ?_) h
  refine And.imp_right (fun h => ?_) h
  refine And.imp_right (fun h => ?_) h
  refine And.imp_right (fun h => ?_) h
  refine And.imp_right (fun h => ?_) h
  refine And.imp_right (fun h => ?_) h
  refine And.imp_right (fun h => ?_) h
  filter_upwards [h] with r hr
  intro bits v hv near bound
  refine Exists.imp (fun c hc => ?_) (hr bits v hv near bound)
  refine Exists.imp (fun c₀ hc => ?_) hc
  refine Exists.imp (fun z hz => ?_) hc
  intro l u a b d
  exact DyadicEndpointInput.wave prime place _ ef ep en nv cap β C D₀ cost _ _ _ (hz l u a b d)
#print axioms curveChosenOrders
end Q484.JointCrystal
