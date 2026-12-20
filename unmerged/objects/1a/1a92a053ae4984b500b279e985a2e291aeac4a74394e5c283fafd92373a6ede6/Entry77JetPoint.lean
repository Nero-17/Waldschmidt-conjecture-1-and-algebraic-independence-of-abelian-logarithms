import Q484.Katz.Entry77SplitEval
import Q484.HeightFull.JetAtPoint
import Q484.HeightComplex.FrameManyDerivation
import Q484.CrystalFull.JetTransportAtPoint
import Q484.SignedFull.DirectJetPower

namespace Q484.Katz
open Q484.Height.MarkedProjection Q484.HeightFull Q484.Signed.Direct MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {L F K U : Type} [Field L] [Field F] [NormedField K] [CharZero K] [Algebra L F] {d : ℕ}

theorem entry77JetPoint_eval {T V : Type} [Fintype T] [Fintype V] (den : T → V)
    (W : Fin d → T × V → MvPolynomial (T × V) L) (q : U → MvPolynomial (T × V) L)
    (x : T → V → F) (σ : F →+* K) (g : T × V → MvPowerSeries (Fin d) K)
    (hx : ∀ t, x t (den t) ≠ 0)
    (h0 : ∀ j : T × V, MvPowerSeries.constantCoeff (g j) = σ (x j.1 j.2 / x j.1 (den j.1)))
    (hw : ∀ i j, eval₂Hom (MvPowerSeries.C.comp (σ.comp (algebraMap L F))) g (W i j) =
      MvPowerSeries.pderiv i (g j)) (u : U) (k : Fin d → ℕ) :
    σ (jetAtPoint den W q x u k) = MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
      (eval₂Hom (MvPowerSeries.C.comp (σ.comp (algebraMap L F))) g (q u)) := by
  let φ := σ.comp (algebraMap L F)
  have comm (f : MvPolynomial (T × V) L) :
      eval₂Hom (MvPowerSeries.C.comp φ) g f = aeval g (MvPolynomial.map φ f) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp; rfl
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | mul_X _ i ih => rw [map_mul,ih,map_mul,map_X,map_mul,aeval_X]; simp
  let r := fun j : T × V => x j.1 j.2 / x j.1 (den j.1)
  have he (f : MvPolynomial (T × V) L) :
      aeval (fun j => σ (r j)) (MvPolynomial.map φ f) = σ (eval r (MvPolynomial.map (algebraMap L F) f)) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | mul_X _ i ih => simp only [map_mul,map_X,aeval_X,eval_X,ih]
  rw [jetAtPoint_on _ _ _ _ hx, orbitBaseJet_mixed, ← mixedJetPoly_map, comm,
    mixedJetPoly_power (fun i j => MvPolynomial.map φ (W i j)) (fun v => MvPolynomial.map φ (q v)) g
      (fun i j => (comm _).symm.trans (hw i j)), ← mixedJetPoly_map]
  simp only [h0]
  exact (he _).symm

abbrev Entry77Axes := Option Unit × Fin 2
abbrev Entry77Labels := fun _ : Entry77Axes => Empty
def entry77JetOrder : Equiv.Perm (Fin 3) where
  toFun := ![2,0,1]
  invFun := ![1,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def entry77JetRename : Equiv.Perm Entry77Vars :=
  (entry77SplitEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) entry77JetOrder))).trans entry77SplitEquiv

def entry77JetAxes (σ : F →+* K) (v : Values (F:=F) Entry77Labels)
    (g₂ : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L) (i : Entry77Axes) :=
  Q484.CrystalFull.jetAtPoint ![σ (v.W i),σ (v.W' i),σ (v.B i)]
    (σ (algebraMap L F (g₂ i))/2)
    (fun j => ![σ (algebraMap L F ((a j).z i)),σ (algebraMap L F ((a j).t i))])

open MvPowerSeries in
def entry77JetSeries (σ : F →+* K) (v : Values (F:=F) Entry77Labels)
    (g₂ : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L) :
    Entry77Vars → MvPowerSeries (Fin d) K
  | (_,none) => 1
  | (_,some (.inl _)) => MvPowerSeries.C (σ v.X) +
      ∑ j, MvPowerSeries.C (σ (algebraMap L F (a j).scalar)) * MvPowerSeries.X j
  | (_,some (.inr (.inl ((none,i),r)))) => entry77JetAxes σ v g₂ a (none,i) (entry77JetOrder r)
  | (_,some (.inr (.inl ((some _,i),r)))) => entry77JetAxes σ v g₂ a (some (),i) r
  | (_,some (.inr (.inr (⟨_,j⟩,_)))) => Empty.elim j

#print axioms entry77JetPoint_eval
end
end Q484.Katz
