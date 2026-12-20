import Q484.SignedFull.KatoPointProjected41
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

theorem katoProjectionReal48 (p : ℕ) [Fact p.Prime]
    {W : WeierstrassCurve.Affine ℚ} [Algebra Ω ℂ] (betti : CurveBetti W Ω) :
    letI : DecidableEq Ω := Classical.typeDecidableEq Ω
    letI : TopologicalSpace (Point (W.baseChange Ω)) := ⊥
    letI : DiscreteTopology (Point (W.baseChange Ω)) := ⟨rfl⟩
    letI := katoPointAction30 W
    let M := ↥(katoTateActual28 p (Point (W.baseChange Ω)))
    let π := fun n => (katoTameActual27 p).comp (cyclotomicLayer p n).subtype
    ∃ (d : ∀ n, katoHOne22 (cyclotomicLayer p (n+1)) M →+ katoHOne22 (cyclotomicLayer p n) M)
      (u : ∀ n, katoHOne22 (π (n+1)).ker M →+ katoHOne22 (π n).ker M)
      (c : ∀ n, katoHOne22 (π n).ker M →+ katoHOne22 (cyclotomicLayer p n) M)
      (C : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d)
      (R : katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u)
      (A : (ZMod p)ˣ → katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u),
        katoPointProjectedLaw41 p (A := fun i => katoHOne22 (cyclotomicLayer p i) M) (B := fun i => katoHOne22 (π i).ker M) d u R C ∧
        (∀ b n, (C b).val n = c n (b.val n)) ∧
        (∀ b, A 1 b = b) ∧ (∀ x y b, A (x*y) b = A x (A y b)) ∧
        (∀ b, R (C b) = ∑ x : (ZMod p)ˣ, A x b) ∧ (∀ b, C (R b) = Fintype.card (ZMod p)ˣ • b) ∧
        ∀ n, ∃ (s : (ZMod p)ˣ → cyclotomicLayer p n) (hs : ∀ x, π n (s x) = x),
          (∀ b (f : (π n).ker → M), b.val = QuotientAddGroup.mk f →
            (c n b).val = QuotientAddGroup.mk (katoTransfer22 (π n) s hs f)) ∧
          (∀ (b : katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d) (f : cyclotomicLayer p n → M), (b.val n).val = QuotientAddGroup.mk f →
            ((R b).val n).val = QuotientAddGroup.mk (fun v : (π n).ker => f v)) ∧
          (∀ x (b : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u) (f : (π n).ker → M), (b.val n).val = QuotientAddGroup.mk f →
            ((A x b).val n).val = QuotientAddGroup.mk (katoConjCochain22 (π n) (s x) f)) := by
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
  refine Exists.imp (fun d hd => ?_) (katoCycloActual27 (M := M) p)
  refine Exists.imp (fun u hu => ?_) hd
  refine Exists.imp (fun c hc => ?_) hu
  refine Exists.imp (fun C hC => ?_) hc
  refine Exists.imp (fun R hR => ?_) hC
  refine Exists.imp (fun A h => ?_) hR
  refine ⟨?_,h⟩
  letI md := katoHOneTowerModule35 p (fun n => ↥(cyclotomicLayer p n)) M
    (katoPointSeparated34 p) d
  letI mu := katoHOneTowerModule35 p (fun n => ↥((π n).ker)) M
    (katoPointSeparated34 p) u
  refine ⟨md,mu,?_,?_⟩
  · intro a
    exact ⟨fun x => katoTowerBasisLinear37 p (katoPointBasis30 p betti)
        (G := fun n => ↥((π n).ker)) u R a x,
      fun y => katoPointTowerLinear38 p betti (cyclotomicLayer p) d C a y⟩
  intro i
  letI ma := katoHOneModule35 p (cyclotomicLayer p i) M
  letI mb := katoHOneModule35 p (π i).ker M
  have first :=  katoTowerProjection39 p (G := fun n => ↥(cyclotomicLayer p n))
    (M := M) (katoPointSeparated34 p) d i
  have second :=  katoTowerProjection39 p (G := fun n => ↥((π n).ker))
    (M := M) (katoPointSeparated34 p) u i
  exact ⟨ma,mb,first.choose,second.choose,first.choose_spec,second.choose_spec⟩

#print axioms katoProjectionReal48
end Q484.Signed


