import Q484.JointCrystal.ManyPairJetSourceFlow
import Q484.JointCrystal.ManyPairJetRename
namespace Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.CrystalFull Q484.Signed.Direct MvPolynomial
noncomputable section
set_option maxHeartbeats 2500000
variable {ι K U : Type} [NormedField K] [CharZero K] {d : ℕ}
local notation "Lab" => (fun _ : Option ι × Fin 2 => Empty)
local notation "Vars" => (Unit × P Lab)

theorem manyPairJetSourceCoeff [Fintype ι] (g₂ : Option ι × Fin 2 → K)
    (a : Fin d → Q484.Height.MarkedProjection.Frame Lab K) (ha : ∀ l, (a l).scalar = 0)
    (q : U → MvPolynomial Vars K) (pt : Unit → P Lab → K)
    (hp : pt () none ≠ 0) (hx : pt () (some (.inl ())) = 0) (u : U) (k : Fin d → ℕ) :
    Q484.HeightFull.jetAtPoint (denom Lab) (fun l => frameManyW g₂ (fun _ j => Empty.elim j) (a l)) q pt u k =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
        (aeval (jetPointFamily (ratio pt ∘ manyPairJetRename ι) (fun i => g₂ i / 2)
          (manyPairJetAxis a)) (manyPairJetSource (q u))) := by
  let z := ratio pt ∘ manyPairJetRename ι
  have hc : (fun j => MvPowerSeries.constantCoeff (manyPairJetSeries z g₂ a j)) = ratio pt := by
    funext j
    rcases j with ⟨⟨⟩,_|(⟨⟩|⟨i,r⟩|⟨⟨_,j⟩,_⟩)⟩
    · simp [manyPairJetSeries,manyPairJetSourceVar,ratio,denom,hp]
    · simp [manyPairJetSeries,manyPairJetSourceVar,ratio,denom,hx]
    · have hs := (jetAtPoint_spec (fun k => z (i,k)) (g₂ i / 2) (manyPairJetAxis a i)).1
      fin_cases r <;> simp [manyPairJetSeries,manyPairJetSourceVar,jetPointFamily,hs] <;> rfl
    · exact Empty.elim j
  rw [Q484.HeightFull.jetAtPoint_on (denom Lab) _ q pt (by rintro ⟨⟩; exact hp), ← manyPairJetSeries_eval,
    mixedJetPoly_power _ q _ (manyPairJetSeries_deriv z g₂ a ha),hc]
  rfl

#print axioms manyPairJetSourceCoeff
end
end Q484.JointCrystal

