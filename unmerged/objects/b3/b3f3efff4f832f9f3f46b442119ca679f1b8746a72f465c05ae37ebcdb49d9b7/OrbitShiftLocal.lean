import Q484.Crystal.TraceSlopeBallPoint
import Q484.HeightFull.OrbitShiftPosition
import Q484.HeightFull.OrbitDeleted
import Q484.HeightFull.MarkedUnitRow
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
  (D : (I ⊕ Bool × Fin 2) → Finset B)

def orbitShiftLocalBad : Finset Rows :=
  univ.filter fun z => ∃ j, ∃ r ∈ D j,
    let R := emb (orbitShiftActual e Q basis β p t z j - r)
    R = 0 ∨ 2 * Real.log ‖(N : K)‖⁻¹ < Real.log (max 1 ‖affineCoords W R false‖)

theorem orbitShiftLocalCover (z : Rows)
    (hz : z ∈ orbitShiftLocalBad e Q basis β p t W emb D) :
    ∃ j, ∃ r ∈ D j,
      let R := emb (orbitShiftActual e Q basis β p t z j - r)
      R = 0 ∨ 2 * Real.log ‖(N : K)‖⁻¹ < Real.log (max 1 ‖affineCoords W R false‖) :=
  (mem_filter.mp hz).2

theorem orbitShiftLocalLambda (z : Rows)
    (hz : z ∉ orbitShiftLocalBad e Q basis β p t W emb D) (j : J) (r : B) (hr : r ∈ D j) :
    let P := orbitShiftActual e Q basis β p t z j
    P ≠ r ∧ emb (P-r) ≠ 0 ∧
      Real.log (max 1 ‖affineCoords W (emb (P-r)) false‖) / 2 ≤ Real.log ‖(N : K)‖⁻¹ := by
  intro P
  have hn : emb (P-r) ≠ 0 := fun h => hz (mem_filter.mpr ⟨mem_univ _,j,r,hr,Or.inl h⟩)
  refine ⟨fun h => hn (by rw [h,sub_self,map_zero]),hn,?_⟩
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm (Real.log _)]
  exact le_of_not_gt fun h => hz (mem_filter.mpr ⟨mem_univ _,j,r,hr,Or.inr h⟩)

theorem orbitShiftLocalRowLambda (z : Rows)
    (hz : z ∉ orbitShiftLocalBad e Q basis β p t W emb D)
    {T : Type} [Fintype T] (j : T → J) (r : T → B) (hr : ∀ i, r i ∈ D (j i)) :
    MarkedUnit.rowLambda (fun i => affineCoords W
      (emb (orbitShiftActual e Q basis β p t z (j i) - r i)) false) ≤
        Fintype.card T * Real.log ‖(N : K)‖⁻¹ := by
  unfold MarkedUnit.rowLambda
  exact (sum_le_sum (s := univ) fun i _ =>
    (orbitShiftLocalLambda e Q basis β p t W emb D z hz (j i) (r i) (hr i)).2.2).trans
      (by simp)

open MarkedProjection

theorem orbitShiftLocalMixed {T : I → Type} [∀ i, Fintype (T i)]
    (pts : ∀ i, T i → B) (z : Rows)
    (hz : z ∉ orbitShiftLocalBad e Q basis β p t W emb (orbitDeleted pts)) (i : I) :
    let P := orbitShiftActual e Q basis β p t z (.inl i)
    let good := fun R : B => R ≠ 0 ∧ emb R ≠ 0 ∧
      Real.log (max 1 ‖affineCoords W (emb R) false‖) / 2 ≤ Real.log ‖(N : K)‖⁻¹
    good P ∧ ∀ k, good (P - pts i k) ∧ good (P + pts i k) := by
  intro P good
  have h (r : B) (hr : r = 0 ∨ ∃ k, r = pts i k ∨ r = -pts i k) : good (P-r) := by
    obtain ⟨h₁,h₂⟩ := orbitShiftLocalLambda e Q basis β p t W emb (orbitDeleted pts)
      z hz (.inl i) r ((orbitDeleted_mem pts i r).mpr hr)
    exact ⟨sub_ne_zero.mpr h₁,h₂⟩
  refine ⟨by simpa using h 0 (.inl rfl),fun k => ⟨h _ (.inr ⟨k,.inl rfl⟩),?_⟩⟩
  simpa only [sub_neg_eq_add] using h _ (.inr ⟨k,.inr rfl⟩)

end
#print axioms orbitShiftLocalBad
#print axioms orbitShiftLocalCover
#print axioms orbitShiftLocalLambda
#print axioms orbitShiftLocalRowLambda
#print axioms orbitShiftLocalMixed
end Q484.Height
