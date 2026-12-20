import Q484.SignedFull.KatoPointActualLinear40
import Q484.SignedFull.KatoTowerLinear39
namespace Q484.Signed
open Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
open scoped Classical
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

def katoPointProjectedLaw41 (p : ℕ) [Fact p.Prime] {A B : ℕ → Type}
    [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
    (d : ∀ n, A (n+1) →+ A n) (u : ∀ n, B (n+1) →+ B n)
    (R : katoCompatible22 (A := A) d →+ katoCompatible22 (A := B) u)
    (C : katoCompatible22 (A := B) u →+ katoCompatible22 (A := A) d) : Prop :=
  ∃ (md : Module ℤ_[p] (katoCompatible22 (A := A) d))
    (mu : Module ℤ_[p] (katoCompatible22 (A := B) u)),
    letI := md
    letI := mu
    (∀ a : ℤ_[p], (∀ x, R (a • x) = a • R x) ∧ (∀ y, C (a • y) = a • C y)) ∧
    ∀ i, ∃ (ma : Module ℤ_[p] (A i)) (mb : Module ℤ_[p] (B i)),
      letI := ma
      letI := mb
      ∃ (r : katoCompatible22 (A := A) d →ₗ[ℤ_[p]] A i)
        (s : katoCompatible22 (A := B) u →ₗ[ℤ_[p]] B i),
        (∀ x, r x = x.val i) ∧ (∀ y, s y = y.val i)

theorem katoPointProjected41 (p : ℕ) [Fact p.Prime]
    {W : WeierstrassCurve.Affine ℚ} [Algebra Ω ℂ] (betti : CurveBetti W Ω) :
    letI : DecidableEq Ω := Classical.typeDecidableEq Ω
    letI : TopologicalSpace (Point (W.baseChange Ω)) := ⊥
    letI : DiscreteTopology (Point (W.baseChange Ω)) := ⟨rfl⟩
    letI := katoPointAction30 W
    let M := ↥(katoTateActual28 p (Point (W.baseChange Ω)))
    let π := fun n => (katoTameActual27 p).comp (cyclotomicLayer p n).subtype
    ∃ (d : ∀ n, katoHOne22 (cyclotomicLayer p (n+1)) M →+ katoHOne22 (cyclotomicLayer p n) M)
      (u : ∀ n, katoHOne22 (π (n+1)).ker M →+ katoHOne22 (π n).ker M)
      (C : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+
        katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d)
      (R : katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d →+
        katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u),
      (∀ b, C (R b) = Fintype.card (ZMod p)ˣ • b) ∧ katoPointProjectedLaw41 p (A := fun i => katoHOne22 (cyclotomicLayer p i) M) (B := fun i => katoHOne22 (π i).ker M) d u R C := by
  run_tac do dbg_trace "LP_TACTIC 44"
  letI : DecidableEq Ω := Classical.typeDecidableEq Ω
  run_tac do dbg_trace "LP_TACTIC 45"
  letI : TopologicalSpace (Point (W.baseChange Ω)) := ⊥
  run_tac do dbg_trace "LP_TACTIC 46"
  letI : DiscreteTopology (Point (W.baseChange Ω)) := ⟨rfl⟩
  run_tac do dbg_trace "LP_TACTIC 47"
  letI := katoPointAction30 W
  let E := Point (W.baseChange Ω)
  let M := ↥(katoTateActual28 p E)
  run_tac do dbg_trace "LP_TACTIC 50"
  letI : ContinuousSMul Γ₀ M := (katoPointTower34 p betti).1
  run_tac do dbg_trace "LP_TACTIC 51"
  letI : CompactSpace M := katoTateBasisCompact29 p (katoPointBasis30 p betti)
  run_tac do dbg_trace "LP_TACTIC 52"
  letI : Module ℤ_[p] M := katoTateModule36 p E
  run_tac do dbg_trace "LP_TACTIC 53"
  letI : ContinuousConstSMul ℤ_[p] M := katoPointScalar40 p E
  let π := fun n => (katoTameActual27 p).comp (cyclotomicLayer p n).subtype
  run_tac do dbg_trace "LP_TACTIC 55"
  letI : ∀ n, SMulCommClass ℤ_[p] (cyclotomicLayer p n) M :=
    fun n => katoPointComm40 p E (cyclotomicLayer p n)
  run_tac do dbg_trace "LP_TACTIC 57"
  letI : ∀ n, SMulCommClass ℤ_[p] (π n).ker M :=
    fun n => katoPointComm40 p E (π n).ker
  dsimp only
  run_tac do dbg_trace "LP_TACTIC 60"
  have src := katoPointResCor39 p betti
  run_tac do dbg_trace "LP_TACTIC 61"
  refine src.elim fun d hd => ?_
  run_tac do dbg_trace "LP_TACTIC 62"
  refine hd.elim fun u hu => ?_
  run_tac do dbg_trace "LP_TACTIC 63"
  refine hu.elim fun C hc => ?_
  run_tac do dbg_trace "LP_TACTIC 64"
  refine hc.elim fun R h => ?_
  run_tac do dbg_trace "LP_TACTIC 65"
  refine ⟨d,u,C,R,h.1,?_⟩
  run_tac do dbg_trace "LP_TACTIC 66"
  letI md := katoHOneTowerModule35 p (fun n => ↥(cyclotomicLayer p n)) M
    (katoPointSeparated34 p) d
  run_tac do dbg_trace "LP_TACTIC 68"
  letI mu := katoHOneTowerModule35 p (fun n => ↥((π n).ker)) M
    (katoPointSeparated34 p) u
  run_tac do dbg_trace "LP_TACTIC 70"
  refine ⟨md,mu,(fun a => h.2 a),?_⟩
  run_tac do dbg_trace "LP_TACTIC 71"
  intro i
  run_tac do dbg_trace "LP_TACTIC 72"
  letI ma := katoHOneModule35 p (cyclotomicLayer p i) M
  run_tac do dbg_trace "LP_TACTIC 73"
  letI mb := katoHOneModule35 p (π i).ker M
  run_tac do dbg_trace "LP_TACTIC 74"
  obtain ⟨r,hr⟩ := katoTowerProjection39 p (G := fun n => ↥(cyclotomicLayer p n))
    (M := M) (katoPointSeparated34 p) d i
  run_tac do dbg_trace "LP_TACTIC 76"
  obtain ⟨s,hs⟩ := katoTowerProjection39 p (G := fun n => ↥((π n).ker))
    (M := M) (katoPointSeparated34 p) u i
  run_tac do dbg_trace "LP_TACTIC 78"
  exact ⟨ma,mb,r,s,hr,hs⟩

#print axioms katoPointProjected41
end Q484.Signed

