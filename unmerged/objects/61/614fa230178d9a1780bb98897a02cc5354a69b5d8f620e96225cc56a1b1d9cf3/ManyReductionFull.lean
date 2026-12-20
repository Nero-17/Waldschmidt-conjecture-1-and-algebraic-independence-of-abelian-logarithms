import Q484.JointCrystal.ManyReductionNonzero
import Q484.JointCrystal.ManyFullWindow
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Criterion
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : Type} [Field K] [NumberField K]
  {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [Normal K Ω]
  {E : Option ι → WeierstrassCurve.Affine K} {betti : ∀ i, CurveBetti (E i) Ω}
  {L : Type} [Field L] [CharZero L] {B : ι → Frame L} {A : Frame ℂ} {U : ι → Frame ℂ}

def ManyReductionFullInput (betti : ∀ i, CurveBetti (E i) Ω)
    (B : ι → Frame L) (A : Frame ℂ) (U : ι → Frame ℂ) : Prop :=
  ∀ (f : MvPolynomial (Empty ⊕ Slots ι) ℚ) (anchor : ι → Fin 5 → ℕ),
    manyAnchorValue f anchor ≠ 0 →
    ∃ (m : ℕ) (e : Words ι m) (Φ : (Words ι m → ℂ) →L[ℂ] ℂ),
      pairColumn m A U e ≠ 0 ∧
      (∀ {D : ℕ} (i : ManyNode ι D), Φ (manyGridVector m A i) = A.det ^ m * manyGridValue f i) ∧
      let d := Fintype.card (Words ι m)
      let x := pairColumn m A U
      let G := symmetryForms (Q484.CrystalFull.Letter ι) (2*m)
      ∃ (k l b : ℕ), 0 < k ∧ l.Prime ∧ 0 < b ∧
        ∀ (j q : ℕ → ℕ) (P : ℕ → Finset ℕ) [∀ r, ∀ t : ↥(P r), Fact t.val.Prime],
          (∀ᶠ r in atTop, DenseSelectedAt e x G k l b d r (j r) (q r) (P r)) →
          (∀ᶠ r in atTop, P r = primeWindowSet (window b r (j r))) →
          ManyReductionWindows betti x G b d j ∧
          ∃ a : ℕ, ∀ᶠ r in atTop,
            let F := stageSystem x G d (level b d) (cutoff b) r (j r)
            let N := Q484.Main.sampledIndex F (P r) (q r)
            ∃ y : ManyNode ι (N^a), manyNodeNat y = anchor ∧
              Nonempty (Arithmetic (equationSpace ℂ F) Φ (manyPhysicalJet m A (manyGridValue f) y) N
                (manyReceivingJet m B y (MvPolynomial.aeval (manyEntries Empty.elim B) f)
                  (manyGridValueOver L f y) = Q484.Readout.pureCoordinates (2*m) (manyDirection ι L)))

theorem ManyReductionFullInput.test (data : ManyReductionFullInput betti B A U)
    (hf : A.det ≠ 0) (he : ∀ i, A.det = (U i).det) (hb' : ∀ i, (B i).det = 1)
    (f : MvPolynomial (Empty ⊕ Slots ι) ℚ) (anchor : ι → Fin 5 → ℕ)
    (ha : manyAnchorValue f anchor ≠ 0) : MvPolynomial.aeval (manyEntries Empty.elim B) f ≠ 0 := by
  obtain ⟨m,e,Φ,one,read,k,l,b,hk,hl,hb,models⟩ := data f anchor ha
  obtain ⟨j,q,P,sel,full,pr⟩ := manySelect_ne m e A U one hk hl hb
  letI := pr
  obtain ⟨C,a,arith⟩ := models j q P sel full
  exact ManyReductionWindows.nonzero sel hb betti C hf he B hb' f anchor ha Φ read a arith

theorem ManyReductionFullInput.kernel (data : ManyReductionFullInput betti B A U)
    (hf : A.det ≠ 0) (he : ∀ i, A.det = (U i).det) (hb' : ∀ i, (B i).det = 1)
    (M : Type) [Field M] [CharZero M] [Algebra M L] [Algebra.IsAlgebraic ℚ M] [IsScalarTower ℚ M L]
    (p : MvPolynomial (Slots ι) M) :
    MvPolynomial.aeval (entries B) p = 0 ↔ p ∈ Ideal.span (Set.range (manyDet (σ:=ι) M)) :=
  manyNode_kernel M B hb' (data.test hf he hb') p

#print axioms ManyReductionFullInput.kernel
end Q484.JointCrystal
