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
  fin_cases r <;> fin_cases k <;> simp [manyPairJetAxis,manyPairUnit,manyPairUnitAxis,ht,Matrix.one_apply]

theorem manyPairMovingW (φ : L →+* K) (g₂ : Option S × Fin 2 → L)
    (l : Fin d) (j : Vars) :
    MvPolynomial.map φ (frameManyW g₂ (fun _ j => Empty.elim j) (manyPairUnit h L l) j) =
      frameManyW (fun i => φ (g₂ i)) (fun _ j => Empty.elim j) (manyPairUnit h K l) j := by
  rcases j with ⟨_,_|(_|⟨i,r⟩|⟨⟨i,j⟩,r⟩)⟩
  · simp [frameManyW]
  · simp [frameManyW,manyPairUnit]
  · by_cases hz : (i.1,0,i.2) = h l <;> by_cases ht : (i.1,1,i.2) = h l <;>
      fin_cases r <;> simp [frameManyW,manyPairUnit,map_ofNat,hz,ht]
  · exact Empty.elim j

theorem manyPairMovingLong (σ : F →+* K) (A : Option S → Polynomial L) (t : L)
    (q : U → MvPolynomial Vars L) {R : Type} [CommRing R] (e : PowerSeries R →+* K)
    (a₁ a₃ b₂ : Option S → PowerSeries R) (x y b : Option S × Fin 2 → PowerSeries R)
    {ok : Prop} (a : Values (F:=F) Lab) (ho : ok) (ha : a.X = 0)
    (hx : ∀ j, σ (a.W j) = e (x j) + e (b₂ j.1)/12)
    (hy : ∀ j, σ (a.W' j) = 2*e (y j) + e (a₁ j.1)*e (x j) + e (a₃ j.1))
    (hb : ∀ j, σ (a.B j) = e (b j) + e (a₁ j.1)/2)
    (u : U) (k : Fin d → ℕ) :
    let φ := σ.comp (algebraMap L F)
    σ (Q484.HeightFull.jetAtPoint (denom Lab)
      (fun l => frameManyW (fun j => (A j.1).eval t) (fun _ j => Empty.elim j) (manyPairUnit h L l))
      q (point ok a) u k) =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
        (aeval (jetPointFamily (jetManyLongAt Prod.fst e a₁ a₃ b₂ x y b)
          (fun j => φ ((A j.1).eval t) / 2) (manyPairUnitAxis h))
            (MvPolynomial.map φ (manyPairJetSource (q u)))) := by
  intro φ
  let pt := fun i j => σ (point ok a i j)
  have hp : pt () none ≠ 0 := by simp [pt,point,ho]
  have hs : pt () (some (.inl ())) = 0 := by simp [pt,point,ho,coord,ha]
  have hv : ratio pt ∘ manyPairJetRename S = jetManyLongAt Prod.fst e a₁ a₃ b₂ x y b := by
    funext j
    rcases j with ⟨i,r⟩
    fin_cases r <;> simp [pt,Function.comp,manyPairJetRename,w,w',Q484.Height.MarkedProjection.b,
      ratio,point,denom,coord,ho,hx,hy,hb,jetManyLongAt,jetLongAt]
  rw [manyPairMovingScalar (denom Lab) _ q (point ok a) σ (by simp [denom,point,ho])]
  simp only [manyPairMovingW]
  rw [manyPairJetSourceCoeff _ (manyPairUnit h K) (fun _ => rfl) _ pt hp hs,
    hv,manyPairMovingAxis,manyPairJetSource_map]

#print axioms manyPairMovingLong
#print axioms manyPairMovingScalar
#print axioms manyPairMovingAxis
#print axioms manyPairMovingW
end
end Q484.JointCrystal


