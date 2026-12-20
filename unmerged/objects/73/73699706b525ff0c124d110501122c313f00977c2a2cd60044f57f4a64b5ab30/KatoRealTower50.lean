import Q484.SignedFull.KatoReal49
namespace Q484.Signed
open Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
open scoped Classical
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

private theorem realLayer50 {I : Type} [Fintype I] {D U X Y : Type}
    [AddCommGroup D] [AddCommGroup U] [AddCommGroup X] [AddCommGroup Y]
    (R : D →+ U) (C : U →+ D) (A : I → U →+ U)
    (x : D →+ X) (y : U →+ Y) (c : Y →+ X)
    (hc : ∀ b, x (C b) = c (y b))
    (tr : ∀ b, R (C b) = ∑ i, A i b)
    (deg : ∀ b, C (R b) = Fintype.card I • b) :
    (∀ b, c (y (R b)) = Fintype.card I • x b) ∧
    (∀ b, y (R (C b)) = ∑ i, y (A i b)) := by
  constructor
  · intro b
    rw [← hc, deg, map_nsmul]
  · intro b
    rw [tr, map_sum]

theorem katoRealTower50 (p : ℕ) [Fact p.Prime]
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
        (∀ n, (∀ b, c n ((R b).val n) = Fintype.card (ZMod p)ˣ • b.val n) ∧
          (∀ b, (R (C b)).val n = ∑ x : (ZMod p)ˣ, (A x b).val n)) ∧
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
  refine Exists.imp (fun d hd => ?_) (katoReal49 p betti)
  refine Exists.imp (fun u hu => ?_) hd
  refine Exists.imp (fun c hc => ?_) hu
  refine Exists.imp (fun C hC => ?_) hc
  refine Exists.imp (fun R hR => ?_) hC
  refine Exists.imp (fun A h => ?_) hR
  refine ⟨?_, h⟩
  intro n
  exact realLayer50 (X := katoHOne22 (cyclotomicLayer p n) M) (Y := katoHOne22 (π n).ker M) R C A
    { toFun := fun b => b.val n
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    { toFun := fun b => b.val n
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (c n) (fun b => h.2.2.1 b n) h.2.2.2.2.2.1 h.2.2.2.2.2.2.1

#print axioms katoRealTower50
end Q484.Signed
