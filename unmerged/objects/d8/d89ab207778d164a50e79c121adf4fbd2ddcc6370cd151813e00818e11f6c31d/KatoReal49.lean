import Q484.SignedFull.KatoStrictNonzero47
import Q484.SignedFull.KatoProjectionReal48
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

private theorem signedReal49 (W : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ W.Point]
    {p : ℕ} [Fact p.Prime] {D U : Type} [AddCommGroup D] [AddCommGroup U]
    (R : D →+ U) (C : U →+ D) (A : (ZMod p)ˣ → U →+ U)
    (one : ∀ b, A 1 b = b) (mul : ∀ x y b, A (x*y) b = A x (A y b))
    (tr : ∀ b, R (C b) = ∑ x : (ZMod p)ˣ, A x b)
    (deg : ∀ b, C (R b) = Fintype.card (ZMod p)ˣ • b)
    (sd : ∀ x : D, (∀ n : ℕ, ∃ y : D, (p ^ n : ℕ) • y = x) → x = 0)
    (su : ∀ x : U, (∀ n : ℕ, ∃ y : U, (p ^ n : ℕ) • y = x) → x = 0) :
    katoStrictNonzeroResult47 W p R C A := by
  apply katoStrictNonzero47 W p R C A
  apply katoStrictMarked46 W p R C A
  apply katoStrictAC44 W p R C A
  apply katoStrictReg41 W p R C A
  apply katoStrictCross40 W p R C A
  apply katoStrictPT32 W p R C A
  apply katoStrictSigns31 W p R C A
  exact katoTransportSignsOfTrace30 W R C A tr deg
    (katoTransportOfSeparated28 (p := p) (R := R) (C := C) (A := A)
      (katoAbstractExtend28 (p := p) R C A one mul) tr deg sd su)

theorem katoReal49 (p : ℕ) [Fact p.Prime]
    {W : WeierstrassCurve.Affine ℚ} [Module.Finite ℤ W.Point] [Algebra Ω ℂ] (betti : CurveBetti W Ω) :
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
        katoStrictNonzeroResult47 W p R C A ∧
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
  let π := fun n => (katoTameActual27 p).comp (cyclotomicLayer p n).subtype
  dsimp only
  refine Exists.imp (fun d hd => ?_) (katoProjectionReal48 p betti)
  refine Exists.imp (fun u hu => ?_) hd
  refine Exists.imp (fun c hc => ?_) hu
  refine Exists.imp (fun C hC => ?_) hc
  refine Exists.imp (fun R hR => ?_) hC
  refine Exists.imp (fun A h => ?_) hR
  refine ⟨?_,h⟩
  exact signedReal49 W (p := p) R C A h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
    (katoCompatibleSeparated28 p (A := fun i => katoHOne22 (cyclotomicLayer p i) M) d
      (fun i => katoHOneSeparated28 p (cyclotomicLayer p i) (katoPointSeparated34 p)))
    (katoCompatibleSeparated28 p (A := fun i => katoHOne22 (π i).ker M) u
      (fun i => katoHOneSeparated28 p (π i).ker (katoPointSeparated34 p)))

#print axioms katoReal49
end Q484.Signed
