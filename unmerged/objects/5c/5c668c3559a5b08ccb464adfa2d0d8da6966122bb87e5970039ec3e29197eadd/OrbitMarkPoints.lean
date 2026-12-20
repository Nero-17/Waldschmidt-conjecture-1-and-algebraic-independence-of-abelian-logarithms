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

theorem orbitMarkInputs [CharZero K] [IsUltrametricDist K] (z : Rows)
    (hz : z ∉ orbitShiftLocalBad e Q basis β p t W emb (orbitDeleted pts))
    (hn : ‖(N:K)‖ = 1) (a : Values (F:=K) M) (g₂ g₃ : I → K) (v : ∀ i, M i → K)
    (hg : ∀ i, ‖g₂ i‖ ≤ 1 ∧ ‖g₃ i‖ ≤ 1)
    (hu : ∀ i j, ‖a.U i j‖ ≤ 1 ∧ ‖(v i j)⁻¹‖ ≤ 1)
    (hw : ∀ i, a.W i = markedX (emb (orbitShiftActual e Q basis β p t z (.inl i)))) :
    let R := fun i => emb (orbitShiftActual e Q basis β p t z (.inl i))
    ∀ x, markedCurveInputs a g₂ g₃ v
      (fun i j => markedX (R i + emb (pts i j)))
      (fun i j => markedX (R i - emb (pts i j))) x → ‖x‖ ≤ 1 := by
  have h := orbitMarkPoints e Q basis β p t W emb pts z hz hn
  intro R x hx
  rcases hx with rfl|rfl|⟨i,rfl|rfl|rfl⟩|⟨i,j,rfl|rfl|rfl|rfl⟩
  · simpa using IsUltrametricDist.norm_natCast_le_one K 2
  · simpa using IsUltrametricDist.norm_natCast_le_one K 4
  · exact (hg i).1
  · exact (hg i).2
  · rw [hw i]; exact (h i).1
  · exact (hu i j).1
  · exact (hu i j).2
  · exact ((h i).2 j).1
  · exact ((h i).2 j).2
end
#print axioms orbitMarkPoints
#print axioms orbitMarkInputs
end Q484.Height
