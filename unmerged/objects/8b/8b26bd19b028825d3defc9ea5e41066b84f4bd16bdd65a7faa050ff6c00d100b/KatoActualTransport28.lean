import Q484.SignedFull.KatoTraceRational23
import Q484.SignedFull.KatoTransport28
import Q484.SignedFull.KatoSeparated28
namespace Q484.Signed
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def katoTransportResult28 (p : ℕ) [Fact p.Prime] {D U : Type}
    [AddCommGroup D] [AddCommGroup U]
    (R : D →+ U) (C : U →+ D) (A : (ZMod p)ˣ → U →+ U) : Prop :=
    ∀ {H V : Type} [AddCommGroup H] [AddCommGroup V]
    [Module ℤ_[p] D] [Module ℤ_[p] U] [Module ℤ_[p] H] [Module ℤ_[p] V]
    [Module ℚ_[p] H] [Module ℚ_[p] V]
    [Module (PowerSeries ℤ_[p]) D] [Module (PowerSeries ℤ_[p]) U]
    [Module (PowerSeries ℤ_[p]) H] [Module (PowerSeries ℤ_[p]) V]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) D]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) U]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) H]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) V]
    [IsScalarTower ℤ_[p] ℚ_[p] H] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (f : D →ₗ[PowerSeries ℤ_[p]] H) (g : U →ₗ[PowerSeries ℤ_[p]] V)
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) f]
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) g],
    ∃ (act : (ZMod p)ˣ →* (V ≃ₗ[ℚ_[p]] V)) (res : H →ₗ[ℚ_[p]] V) (cor : V →ₗ[ℚ_[p]] H),
      (∀ b, res (f b) = g (R b)) ∧ (∀ b, cor (g b) = f (C b)) ∧
      (∀ x b, act x (g b) = g (A x b)) ∧
      (∀ y, res (cor y) = ∑ x : (ZMod p)ˣ, act x y) ∧
      (∀ y, cor (res y) = (Fintype.card (ZMod p)ˣ : ℚ_[p]) • y)

set_option backward.isDefEq.respectTransparency true
theorem katoTransportOfSeparated28 {p : ℕ} [Fact p.Prime] {D U : Type}
    [AddCommGroup D] [AddCommGroup U]
    {R : D →+ U} {C : U →+ D} {A : (ZMod p)ˣ → U →+ U}
    (extension : katoExtension28 p R C A)
    (tr : ∀ b, R (C b) = ∑ x : (ZMod p)ˣ, A x b)
    (deg : ∀ b, C (R b) = Fintype.card (ZMod p)ˣ • b)
    (sd : ∀ x : D, (∀ n : ℕ, ∃ y : D, (p ^ n : ℕ) • y = x) → x = 0)
    (su : ∀ x : U, (∀ n : ℕ, ∃ y : U, (p ^ n : ℕ) • y = x) → x = 0) :
    katoTransportResult28 p R C A := by
  unfold katoTransportResult28
  intro H V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g _ _
  obtain ⟨act,res,cor,hr,hc,ha⟩ := katoTransport28 (p := p) f g extension sd su
  exact ⟨act,res,cor,hr,hc,ha,katoTraceRational23 f g R C A tr deg act res cor hr hc ha⟩

private theorem transportFamilies32 {p : ℕ} [Fact p.Prime]
    {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
    (sx : ∀ n, ∀ x : X n, (∀ k : ℕ, ∃ y : X n, (p ^ k : ℕ) • y = x) → x = 0)
    (sy : ∀ n, ∀ x : Y n, (∀ k : ℕ, ∃ y : Y n, (p ^ k : ℕ) • y = x) → x = 0)
    (src : ∃ (d : ∀ n, X (n+1) →+ X n) (u : ∀ n, Y (n+1) →+ Y n)
      (C : katoCompatible22 (A := Y) u →+ katoCompatible22 (A := X) d)
      (R : katoCompatible22 (A := X) d →+ katoCompatible22 (A := Y) u)
      (A : (ZMod p)ˣ → katoCompatible22 (A := Y) u →+ katoCompatible22 (A := Y) u),
      (∀ b, R (C b) = ∑ x : (ZMod p)ˣ, A x b) ∧
      (∀ b, C (R b) = Fintype.card (ZMod p)ˣ • b) ∧ katoExtension28 p R C A) :
    ∃ (d : ∀ n, X (n+1) →+ X n) (u : ∀ n, Y (n+1) →+ Y n)
      (C : katoCompatible22 (A := Y) u →+ katoCompatible22 (A := X) d)
      (R : katoCompatible22 (A := X) d →+ katoCompatible22 (A := Y) u)
      (A : (ZMod p)ˣ → katoCompatible22 (A := Y) u →+ katoCompatible22 (A := Y) u),
      (∀ b, R (C b) = ∑ x : (ZMod p)ˣ, A x b) ∧
      (∀ b, C (R b) = Fintype.card (ZMod p)ˣ • b) ∧ katoTransportResult28 p R C A := by
  obtain ⟨d,u,C,R,A,tr,deg,ext⟩ := src
  exact ⟨d,u,C,R,A,tr,deg,katoTransportOfSeparated28 (p := p) ext tr deg
    (katoCompatibleSeparated28 p (A := X) d sx) (katoCompatibleSeparated28 p (A := Y) u sy)⟩

theorem katoActualTransport28 (p : ℕ) [Fact p.Prime] {M : Type}
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ₀ M] [ContinuousSMul Γ₀ M] [CompactSpace M] [T2Space M]
    (sep : ∀ x : M, (∀ n : ℕ, ∃ y : M, (p ^ n : ℕ) • y = x) → x = 0) :
    let π := fun n => (katoTameActual27 p).comp (cyclotomicLayer p n).subtype
    ∃ (d : ∀ n, katoHOne22 (cyclotomicLayer p (n+1)) M →+ katoHOne22 (cyclotomicLayer p n) M)
      (u : ∀ n, katoHOne22 (π (n+1)).ker M →+ katoHOne22 (π n).ker M)
      (C : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d)
      (R : katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u)
      (A : (ZMod p)ˣ → katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u),
      (∀ b, R (C b) = ∑ x : (ZMod p)ˣ, A x b) ∧
      (∀ b, C (R b) = Fintype.card (ZMod p)ˣ • b) ∧ katoTransportResult28 p R C A := by
  classical
  intro π
  exact transportFamilies32 (p := p)
    (X := fun n => katoHOne22 (cyclotomicLayer p n) M)
    (Y := fun n => katoHOne22 (π n).ker M)
    (fun n => katoHOneSeparated28 p (cyclotomicLayer p n) sep)
    (fun n => katoHOneSeparated28 p (π n).ker sep)
    (katoActualExtend28 (M := M) p)

#print axioms katoActualTransport28
end Q484.Signed


