import Q484.SignedFull.KatoPointTowerLinear38
import Q484.SignedFull.KatoActualExtend28

namespace Q484.Signed
open Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
open scoped Classical
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

def katoPointResCorLaw39 (p : ℕ) [Fact p.Prime] {D U : Type}
    [AddCommGroup D] [AddCommGroup U] (R : D →+ U) (C : U →+ D) : Prop :=
  ∀ [Module ℤ_[p] D] [Module ℤ_[p] U] (a : ℤ_[p]),
    (∀ x, R (a • x) = a • R x) ∧ (∀ y, C (a • y) = a • C y)

theorem katoPointResCor39 (p : ℕ) [Fact p.Prime]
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
      (∀ b, C (R b) = Fintype.card (ZMod p)ˣ • b) ∧ katoPointResCorLaw39 p R C := by
  letI : DecidableEq Ω := Classical.typeDecidableEq Ω
  letI : TopologicalSpace (Point (W.baseChange Ω)) := ⊥
  letI : DiscreteTopology (Point (W.baseChange Ω)) := ⟨rfl⟩
  letI := katoPointAction30 W
  letI : ContinuousSMul Γ₀ (katoTateActual28 p (Point (W.baseChange Ω))) :=
    (katoPointTower34 p betti).1
  dsimp only
  let π := fun n => (katoTameActual27 p).comp (cyclotomicLayer p n).subtype
  have src := katoActualExtend28 (M := ↥(katoTateActual28 p (Point (W.baseChange Ω)))) p
  refine src.elim fun d hd => ?_
  refine hd.elim fun u hu => ?_
  refine hu.elim fun C hc => ?_
  refine hc.elim fun R hr => ?_
  refine hr.elim fun _ h => ?_
  refine ⟨d,u,C,R,h.2.1,?_⟩
  unfold katoPointResCorLaw39
  intro _ _ a
  exact ⟨fun x => katoTowerBasisLinear37 p (katoPointBasis30 p betti)
      (G := fun n => ↥((π n).ker)) u R a x,
    fun y => katoPointTowerLinear38 p betti (cyclotomicLayer p) d C a y⟩

#print axioms katoPointResCor39
end Q484.Signed
