import Q484.HeightFull.OrbitMarkIntegral
import Q484.HeightFull.MarkedCurvePoints
namespace Q484.Height
open Q484.Crystal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))
variable {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
  (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
  (β : killedBy N U ≃+ ZMod N × ZMod N)
  (p : E →+ (I → B)) (t : U →+ B)
  {K : Type} [NormedField K] [DecidableEq K]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic] (emb : B →+ W.Point)
open MarkedProjection
variable {M : I → Type} [∀ i, Fintype (M i)] (pts : ∀ i, M i → B)
open Q484.HeightFull WeierstrassCurve.Affine
theorem orbitMarkPoints [CharZero K] (z : Rows)
    (hz : z ∉ orbitShiftLocalBad e Q basis β p t W emb (orbitDeleted pts))
    (hn : ‖(N:K)‖ = 1) (i : I) :
    let R := emb (orbitShiftActual e Q basis β p t z (.inl i))
    ‖markedX R‖ ≤ 1 ∧ ∀ j, ‖markedX (R + emb (pts i j))‖ ≤ 1 ∧
      ‖markedX (R - emb (pts i j))‖ ≤ 1 := by
  intro R
  have eq (P : W.Point) : markedX P = affineCoords W P false := by cases P <;> rfl
  have h := orbitMarkFamily_integral e Q basis β p t W emb pts z hz hn
  refine ⟨?_,fun j => ⟨?_,?_⟩⟩
  · rw [eq]
    exact (h (.inl (.inl i))).2
  · rw [eq]
    simpa only [orbitMarkFamily,map_add,R] using (h (.inr (⟨i,j⟩,true))).2
  · rw [eq]
    simpa only [orbitMarkFamily,map_sub,R] using (h (.inr (⟨i,j⟩,false))).2

end
#print axioms orbitMarkPoints
end Q484.Height
