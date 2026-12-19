import Q484.JointCrystal.ManyNodeNonzero
import Q484.JointCrystal.ManyNodeKernel
import Q484.JointCrystal.ManySelect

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

def ManyFullWindowInput (betti : ∀ i, CurveBetti (E i) Ω)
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
          Nonempty (ManyNodeModels betti e x G k b d j q P) ∧
          ∃ a : ℕ, ∀ᶠ r in atTop,
            let F := stageSystem x G d (level b d) (cutoff b) r (j r)
            let N := Q484.Main.sampledIndex F (P r) (q r)
            ∃ y : ManyNode ι (N^a), manyNodeNat y = anchor ∧
              Nonempty (Arithmetic (equationSpace ℂ F) Φ (manyPhysicalJet m A (manyGridValue f) y) N
                (manyReceivingJet m B y (MvPolynomial.aeval (manyEntries Empty.elim B) f)
                  (manyGridValueOver L f y) = Q484.Readout.pureCoordinates (2*m) (manyDirection ι L)))

theorem ManyFullWindowInput.test (data : ManyFullWindowInput betti B A U)
    (hg : ∀ᶠ l in cofinite, GoodPlace betti l)
    (hf : A.det ≠ 0) (he : ∀ i, A.det = (U i).det) (hb' : ∀ i, (B i).det = 1)
    (f : MvPolynomial (Empty ⊕ Slots ι) ℚ) (anchor : ι → Fin 5 → ℕ)
    (ha : manyAnchorValue f anchor ≠ 0) : MvPolynomial.aeval (manyEntries Empty.elim B) f ≠ 0 := by
  obtain ⟨m,e,Φ,one,read,k,l,b,hk,hl,hb,models⟩ := data f anchor ha
  obtain ⟨j,q,P,sel,full,pr⟩ := manySelect_ne m e A U one hk hl hb
  letI := pr
  obtain ⟨⟨C⟩,a,arith⟩ := models j q P sel full
  refine ManyNodeModels.nonzero sel rfl (δ:=1) one_pos le_rfl ?_ hb betti C hg hf he
    B hb' f anchor ha Φ read a arith
  filter_upwards [full] with r hr
  simp [hr]

theorem ManyFullWindowInput.kernel (data : ManyFullWindowInput betti B A U)
    (hg : ∀ᶠ l in cofinite, GoodPlace betti l)
    (hf : A.det ≠ 0) (he : ∀ i, A.det = (U i).det) (hb' : ∀ i, (B i).det = 1)
    (M : Type) [Field M] [CharZero M] [Algebra M L] [Algebra.IsAlgebraic ℚ M] [IsScalarTower ℚ M L]
    (p : MvPolynomial (Slots ι) M) :
    MvPolynomial.aeval (entries B) p = 0 ↔ p ∈ Ideal.span (Set.range (manyDet (σ:=ι) M)) :=
  manyNode_kernel M B hb' (data.test hg hf he hb') p

end Q484.JointCrystal

