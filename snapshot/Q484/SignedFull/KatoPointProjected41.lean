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
  refine Exists.imp (fun d hd => ?_) (katoPointResCor39 p betti)
  refine Exists.imp (fun u hu => ?_) hd
  refine Exists.imp (fun C hc => ?_) hu
  refine Exists.imp (fun R h => ?_) hc
  refine And.imp_right (fun linear => ?_) h
  letI md := katoHOneTowerModule35 p (fun n => ↥(cyclotomicLayer p n)) M
    (katoPointSeparated34 p) d
  letI mu := katoHOneTowerModule35 p (fun n => ↥((π n).ker)) M
    (katoPointSeparated34 p) u
  refine ⟨md,mu,(fun a => linear a),?_⟩
  intro i
  letI ma := katoHOneModule35 p (cyclotomicLayer p i) M
  letI mb := katoHOneModule35 p (π i).ker M
  have first :=  katoTowerProjection39 p (G := fun n => ↥(cyclotomicLayer p n))
    (M := M) (katoPointSeparated34 p) d i
  have second :=  katoTowerProjection39 p (G := fun n => ↥((π n).ker))
    (M := M) (katoPointSeparated34 p) u i
  exact ⟨ma,mb,first.choose,second.choose,first.choose_spec,second.choose_spec⟩

#print axioms katoPointProjected41
end Q484.Signed

