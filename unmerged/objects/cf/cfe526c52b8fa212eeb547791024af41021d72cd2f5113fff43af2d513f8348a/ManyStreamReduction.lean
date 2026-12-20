import Q484.SingleCrystal.ChainEvent
import Q484.JointCrystal.CurveBoxCoefficients
import Q484.CrystalFull.ManyCombined
import Q484.JointCrystal.ManyNodeStage

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter Finset
open Q484.SingleCrystal Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def ManyStreamModels {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {K : Type} [Field K] [NumberField K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [Normal K Ω]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (e : Words ι m) (x : Words ι m → ℂ) (initial : Set (Words ι m → ℤ))
    (k b d : ℕ) (j q : ℕ → ℕ) (P : ℕ → Finset ℕ) [∀ r, ∀ l : ↥(P r), Fact l.val.Prime] : Prop :=
  let F := fun r => stageSystem x initial d (level b d) (cutoff b) r (j r)
  let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
  ∃ (a c : ℝ) (deg : ℕ), 1 / (b : ℝ) ≤ a ∧ 0 < c ∧
    ∀ (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (Words ι m → ZMod l.val))
      (h : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)),
    ∀ᶠ r in atTop,
      let s := Q484.Main.sampledIndex (F r) (P r) (q r)
      let N := s^k
      ∀ [NeZero N] (hq : q r ∣ N) (hd : ∀ l : ↥(P r), l.val ∣ N),
      ∃ (M : IntermediateField K Ω) (_ : FiniteDimensional K M) (_ : IsGalois K M)
        (_ : NumberField M) (_ : IsScalarTower ℚ K M) (_ : Fintype (M ≃ₐ[K] M))
        (act : (M ≃ₐ[K] M) →* CoordinateAut (Words ι m) N),
        (∀ g : Ω ≃ₐ[K] Ω, ∀ l, reduceRepresentation (hd l) act (g.restrictNormal M) =
          poolGalois betti m (P r) g l) ∧ Q484.Local.complexBallApproximation M ∧
        ∀ z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l,
          let event := fun g : M ≃ₐ[K] M => complementEvent (W r) (B r) (h r)
            (fun l => reduceRepresentation (hd l) act) (Q484.Scales.count b r (j r)) g z
          (badSet event).Nonempty → Nonempty (OrbitStream event (auxU k s) s deg
            ((s : ℝ)*smoothR s^c) (smoothR s) (precision a s (degree b r (j r))))

theorem ManyStreamModels.reduction {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {e : (Words ι m)} {x : (Words ι m) → ℂ} {initial : Set ((Words ι m) → ℤ)} {k p b d : ℕ}
    {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} [inst : ∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e x initial k p b d r (j r) (q r) (P r))
    (tests : Finset (Fin 5 → ℤ)) {good : Nat.Primes → Prop} (hg : ∀ᶠ l in cofinite, good l) (hd : d = Fintype.card (Words ι m))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, let y := window b r (j r); P r ⊆ primeWindowSet y ∧
      δ * ((primeWindowSet y).card : ℝ) ≤ ((P r).card : ℝ))
    (hb : 0 < b)
    {K : Type} [Field K] [NumberField K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [Normal K Ω]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (C : ManyStreamModels betti e x initial k b d j q P) (hk : 0 < k) {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ) :
    let F := fun r => stageSystem x initial d (level b d) (cutoff b) r (j r)
    ∀ᶠ r in atTop, Nonempty (ReductionWindow betti good m (equationSpace ℂ (F r)) tests) := by
  classical
  let F := fun r => stageSystem x initial d (level b d) (cutoff b) r (j r)
  let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
  obtain ⟨a,c,deg,ha,hc,build⟩ := C
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  choose B h using fun r (l : ↥(P r)) => Submodule.exists_isCompl (W r l)
  letI : ∀ r, ∀ l : ↥(P r), Fintype (B r l →ₗ[ZMod l.val] W r l) :=
    fun r l => by
      letI : Finite (B r l →ₗ[ZMod l.val] W r l) :=
        Finite.of_injective (fun f : B r l →ₗ[ZMod l.val] W r l => ⇑f)
          (fun _ _ he => LinearMap.ext (congrFun he))
      exact Fintype.ofFinite _
  refine tate_reduction_selected sel tests hg hd hδ hδ1 hp hb a ha betti
    (Module.finrank ℚ K : ℝ) B h ?_
  filter_upwards [sel,build B h,eventually_gt_atTop 0,
    eventual_complement_upper (curveBoxScales hb sel) hk ha0 hc deg] with r hs hm hr bound
  obtain ⟨_,_,_,_,_,hN,haux,hdv,_⟩ := hs.sampling
  letI : NeZero ((sampledIndex (F r) (P r) (q r))^k) := ⟨hN.ne'⟩
  obtain ⟨M,fd,gal,nf,tower,fin,act,agree,fw,stream⟩ := hm haux hdv
  letI := poolFintype betti m (P r)
  intro z
  let ρ := fun l => reduceRepresentation (hdv l) act
  have ht : 0 < Q484.Scales.count b r (j r) := pow_pos hr _
  refine (pool_ratio betti m (P r) ρ (AlgEquiv.restrictNormalHom M)
    (AlgEquiv.restrictNormalHom_surjective Ω) agree (W r) (B r) (h r) _ z).trans_le ?_
  refine (bound (F:=K) (K:=M) planes fw
    (fun g => complementEvent (W r) (B r) (h r) ρ (Q484.Scales.count b r (j r)) g z)
    ?_ (stream z)).2.le
  intro g hg hg1
  subst g
  exact complementEvent_not_one (W r) (B r) (h r) ρ ht z hg

#print axioms ManyStreamModels.reduction
end Q484.JointCrystal
