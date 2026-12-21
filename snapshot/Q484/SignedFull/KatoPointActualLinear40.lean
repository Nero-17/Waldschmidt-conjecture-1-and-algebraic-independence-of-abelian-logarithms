import Q484.SignedFull.KatoPointResCor39
import Q484.SignedFull.KatoPointScalar40
import Q484.SignedFull.KatoCompatibleModule35

namespace Q484.Signed
open Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
open scoped Classical
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

def katoPointActualLaw40 (p : ℕ) [Fact p.Prime] {D U : Type}
    [AddCommGroup D] [AddCommGroup U] (R : D →+ U) (C : U →+ D) : Prop :=
  ∃ (md : Module ℤ_[p] D) (mu : Module ℤ_[p] U),
    letI := md
    letI := mu
    ∀ a : ℤ_[p],
    (∀ x, R (a • x) = a • R x) ∧ (∀ y, C (a • y) = a • C y)

theorem katoPointActualLinear40 (p : ℕ) [Fact p.Prime]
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
      (∀ b, C (R b) = Fintype.card (ZMod p)ˣ • b) ∧ katoPointActualLaw40 p R C := by
  letI : DecidableEq Ω := Classical.typeDecidableEq Ω
  letI : TopologicalSpace (Point (W.baseChange Ω)) := ⊥
  letI : DiscreteTopology (Point (W.baseChange Ω)) := ⟨rfl⟩
  letI := katoPointAction30 W
  let E := Point (W.baseChange Ω)
  let M := ↥(katoTateActual28 p E)
  letI : ContinuousSMul Γ₀ M := (katoPointTower34 p betti).1
  letI : CompactSpace M := katoTateBasisCompact29 p (katoPointBasis30 p betti)
  letI : Module ℤ_[p] M := katoTateModule36 p E
  letI : ContinuousConstSMul ℤ_[p] M := katoPointScalar40 p E
  let π := fun n => (katoTameActual27 p).comp (cyclotomicLayer p n).subtype
  letI : ∀ n, SMulCommClass ℤ_[p] (cyclotomicLayer p n) M :=
    fun n => katoPointComm40 p E (cyclotomicLayer p n)
  letI : ∀ n, SMulCommClass ℤ_[p] (π n).ker M :=
    fun n => katoPointComm40 p E (π n).ker
  dsimp only
  have src := katoPointResCor39 p betti
  refine src.elim fun d hd => ?_
  refine hd.elim fun u hu => ?_
  refine hu.elim fun C hc => ?_
  refine hc.elim fun R h => ?_
  refine ⟨d,u,C,R,h.1,?_⟩
  letI md := katoHOneTowerModule35 p (fun n => ↥(cyclotomicLayer p n)) M
    (katoPointSeparated34 p) d
  letI mu := katoHOneTowerModule35 p (fun n => ↥((π n).ker)) M
    (katoPointSeparated34 p) u
  exact ⟨md,mu,fun a => h.2 a⟩

#print axioms katoPointActualLinear40
end Q484.Signed
