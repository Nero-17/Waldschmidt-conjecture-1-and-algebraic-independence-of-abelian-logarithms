import Q484.JointCrystal.ManyPairReceiveJet
import Q484.JointCrystal.ManyPairJetSourceCoeff
namespace Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.CrystalFull Q484.Crystal MvPolynomial Matrix
noncomputable section
set_option maxHeartbeats 2400000
variable {S L F K V U : Type} [Fintype S] [DecidableEq S] [Field L] [CharZero L]
  [Field F] [Algebra L F] [NormedField K] [CharZero K] {d : ℕ}
local notation "Lab" => (fun _ : Option S × Fin 2 => Empty)
local notation "Axis" => ((Option S × Fin 2) × Fin 3)

theorem manyPairSourceRename (f : MvPolynomial Axis K) :
    manyPairJetSource (rename (manyPairJetRename S) f) = f := by
  unfold manyPairJetSource
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j hp =>
    rw [map_mul,rename_X,map_mul,hp,aeval_X]
    rcases j with ⟨i,r⟩
    fin_cases r <;> simp [manyPairJetRename,manyPairJetSourceVar,w,w',b]

variable (h : Fin d ≃ Letter S)
def manyPairUnitAxis (i : Option S × Fin 2) (l : Fin d) (r : Fin 2) : K :=
  if i.1 = (h l).1 ∧ i.2 = (h l).2.2 then (1 : Q484.CrystalFull.Frame K) r (h l).2.1 else 0

theorem manyPairReceiveAxis (B : S → Q484.CrystalFull.Frame K) :
    manyPairJetAxis (manyPairReceiveFrame h B) =
      fun i l => (i.1.elim (1 : Q484.CrystalFull.Frame K) B) *ᵥ manyPairUnitAxis h i l := by
  funext i l r
  by_cases e : i.1 = (h l).1 ∧ i.2 = (h l).2.2
  · generalize ht : (h l).2.1 = t
    fin_cases r <;> fin_cases t <;>
      simp [manyPairJetAxis,manyPairReceiveFrame,manyJetBlock,leftFamily,manyPairUnitAxis,
        mulVec,dotProduct,Fin.sum_univ_two,Matrix.one_apply,e,ht]
  · fin_cases r <;>
      simp [manyPairJetAxis,manyPairReceiveFrame,manyJetBlock,leftFamily,manyPairUnitAxis,
        mulVec,dotProduct,Fin.sum_univ_two,e]

theorem manyPairReceiveTransport (lift : S × Fin 5 → V) (σ : F →+* K)
    (B : S → Q484.CrystalFull.Frame K) (z : V → K)
    (hz : ∀ i, fiveShears (fun j => z (lift (i,j))) = B i)
    (A D : Option S → Polynomial L) (f : U → MvPolynomial Axis L) (t : L) (H : ℕ)
    {ok : Prop} (a : Values (F:=F) Lab) (ho : ok) (ha : a.X = 0) (u : U) (k : Fin d → ℕ) :
    let Q := fun v => jetManyTransport Prod.fst A D (f v) t H
    let φ := σ.comp (algebraMap L F)
    eval z (MvPolynomial.map σ (manyPairSymbolicJet (denom Lab)
      (manyPairSymbolicW h lift F (fun i => (A i.1).eval 0))
      (fun v => rename (manyPairJetRename S) (Q v)) (point ok a) u k)) =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
        (aeval (jetPointFamily (fun j : Axis => ![σ (a.W j.1),σ (a.W' j.1),σ (a.B j.1)] j.2)
          (fun i => φ ((A i.1).eval 0) / 2)
          (fun i l => (i.1.elim (1 : Q484.CrystalFull.Frame K) B) *ᵥ manyPairUnitAxis h i l))
            (MvPolynomial.map φ (Q u))) := by
  intro Q φ
  let pt := fun i j => σ (point ok a i j)
  have hp : pt () none ≠ 0 := by simp [pt,point,ho]
  have hx : pt () (some (.inl ())) = 0 := by simp [pt,point,ho,coord,ha]
  have hv : ratio pt ∘ manyPairJetRename S =
      fun j : Axis => ![σ (a.W j.1),σ (a.W' j.1),σ (a.B j.1)] j.2 := by
    funext j
    rcases j with ⟨i,r⟩
    fin_cases r <;> simp [pt,Function.comp,manyPairJetRename,w,w',b,ratio,point,denom,coord,ho]
  rw [manyPairReceiveJet h lift σ _ B z hz]
  dsimp only
  rw [manyPairJetSourceCoeff _ (manyPairReceiveFrame h B) (fun _ => rfl) _ pt hp hx,
    hv,manyPairReceiveAxis,map_rename,manyPairSourceRename]
  rfl
#print axioms manyPairReceiveTransport
end
end Q484.JointCrystal

