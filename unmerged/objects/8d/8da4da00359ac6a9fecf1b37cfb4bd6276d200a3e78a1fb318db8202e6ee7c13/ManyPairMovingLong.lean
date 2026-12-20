import Q484.JointCrystal.ManyPairReceiveTransport
import Q484.JointCrystal.ManyPairForms
import Q484.CrystalFull.JetManyLong
namespace Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.CrystalFull MvPolynomial Matrix Q484.HeightFull
noncomputable section
set_option maxHeartbeats 2400000
variable {S L F K U : Type} [Fintype S] [DecidableEq S] [Field L] [CharZero L]
  [Field F] [Algebra L F] [NormedField K] [CharZero K] {d : ℕ}
local notation "Lab" => (fun _ : Option S × Fin 2 => Empty)
local notation "Vars" => (Unit × P Lab)
local notation "Axis" => ((Option S × Fin 2) × Fin 3)

theorem manyPairMovingScalar {T V : Type} [Fintype T] [Fintype V] (den : T → V)
    (W : Fin d → T × V → MvPolynomial (T × V) L) (q : U → MvPolynomial (T × V) L)
    (x : T → V → F) (σ : F →+* K) (hx : ∀ t, x t (den t) ≠ 0)
    (u : U) (k : Fin d → ℕ) :
    let φ := σ.comp (algebraMap L F)
    σ (Q484.HeightFull.jetAtPoint den W q x u k) =
      Q484.HeightFull.jetAtPoint den (fun l j => MvPolynomial.map φ (W l j))
        (fun v => MvPolynomial.map φ (q v)) (fun t j => σ (x t j)) u k := by
  intro φ
  let r := fun j : T × V => x j.1 j.2 / x j.1 (den j.1)
  have he (f : MvPolynomial (T × V) L) :
      aeval (fun j => σ (r j)) (MvPolynomial.map φ f) = σ (eval r (MvPolynomial.map (algebraMap L F) f)) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | mul_X _ i ih => simp only [map_mul,map_X,aeval_X,eval_X,ih]
  rw [jetAtPoint_on den W q x hx, orbitBaseJet_mixed, ← mixedJetPoly_map,
    jetAtPoint_on den _ _ (fun t j => σ (x t j)) (fun t => by simpa using hx t),
    ← mixedJetPoly_map φ W q, ← he]
  simp only [r,map_div₀]
  rfl

variable (h : Fin d ≃ Letter S)
theorem manyPairMovingAxis :
    manyPairJetAxis (manyPairUnit h K) = manyPairUnitAxis (K:=K) h := by
  funext i l r
  generalize ht : h l = t
  rcases t with ⟨s,k,j⟩
  fin_cases r <;> simp [manyPairJetAxis,manyPairUnit,manyPairUnitAxis,ht,Matrix.one_apply,
    ite_and,ite_comm]

theorem manyPairMovingW (φ : L →+* K) (g₂ : Option S × Fin 2 → L)
    (l : Fin d) (j : Vars) :
    MvPolynomial.map φ (frameManyW g₂ (fun _ j => Empty.elim j) (manyPairUnit h L l) j) =
      frameManyW (fun i => φ (g₂ i)) (fun _ j => Empty.elim j) (manyPairUnit h K l) j := by
  rcases j with ⟨_,_|(_|⟨i,r⟩|⟨⟨i,j⟩,r⟩)⟩
  · simp [frameManyW]
  · simp [frameManyW,manyPairUnit]
  · fin_cases r <;> simp [frameManyW,manyPairUnit,map_ofNat,apply_ite φ]
  · exact Empty.elim j

#print axioms manyPairMovingScalar
#print axioms manyPairMovingAxis
#print axioms manyPairMovingW
end
end Q484.JointCrystal
