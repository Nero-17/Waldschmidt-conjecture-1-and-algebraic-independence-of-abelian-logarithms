import Q484.JointCrystal.ManyPairJetSource
import Q484.HeightComplex.FrameManyDerivation
import Q484.SignedFull.DirectJetPower
import Q484.CrystalFull.JetTransportAtPoint
import Q484.HeightFull.JetAtPoint
namespace Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.CrystalFull Q484.Signed.Direct Q484.Smooth MvPolynomial
noncomputable section
set_option maxHeartbeats 2500000
variable {ι K : Type} [NormedField K] [CharZero K] {d : ℕ}
local notation "Lab" => (fun _ : Option ι × Fin 2 => Empty)
local notation "Vars" => (Unit × P Lab)
local notation "Axis" => ((Option ι × Fin 2) × Fin 3)
variable (z : Axis → K) (g₂ : Option ι × Fin 2 → K)
  (a : Fin d → Q484.Height.MarkedProjection.Frame Lab K)

def manyPairJetAxis (i : Option ι × Fin 2) (l : Fin d) : Fin 2 → K :=
  ![(a l).z i,(a l).t i]

def manyPairJetSeries (j : Vars) : MvPowerSeries (Fin d) K :=
  aeval (jetPointFamily z (fun i => g₂ i / 2) (manyPairJetAxis a)) (manyPairJetSourceVar (F:=K) j)

theorem manyPairJetSeries_deriv (ha : ∀ l, (a l).scalar = 0)
    (l : Fin d) (j : Vars) :
    aeval (manyPairJetSeries z g₂ a) (frameManyW g₂ (fun _ j => Empty.elim j) (a l) j) =
      MvPowerSeries.pderiv l (manyPairJetSeries z g₂ a j) := by
  rcases j with ⟨⟨⟩,_|(_|⟨i,r⟩|⟨⟨_,j⟩,_⟩)⟩
  · simp [manyPairJetSeries,manyPairJetSourceVar,frameManyW]
  · simp [manyPairJetSeries,manyPairJetSourceVar,frameManyW,ha]
  · obtain ⟨hx,hy,hb⟩ := (jetAtPoint_spec (fun k => z (i,k)) (g₂ i / 2) (manyPairJetAxis a i)).2
    fin_cases r <;> simp [manyPairJetSeries,manyPairJetSourceVar,frameManyW,w,w',jetPointFamily,
      hx,hy,hb,MvPowerSeries.algebraMap_apply] <;>
      simp [manyPairJetAxis,map_ofNat,add_comm]
  · exact Empty.elim j

theorem manyPairJetSeries_eval (p : MvPolynomial Vars K) :
    aeval (manyPairJetSeries z g₂ a) p =
      aeval (jetPointFamily z (fun i => g₂ i / 2) (manyPairJetAxis a)) (manyPairJetSource p) := by
  unfold manyPairJetSource
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,aeval_X,hp,manyPairJetSeries]

#print axioms manyPairJetSeries_deriv
#print axioms manyPairJetSeries_eval
end
end Q484.JointCrystal
