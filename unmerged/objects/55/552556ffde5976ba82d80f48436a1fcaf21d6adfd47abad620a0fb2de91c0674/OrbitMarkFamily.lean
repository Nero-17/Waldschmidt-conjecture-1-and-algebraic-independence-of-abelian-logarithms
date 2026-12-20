import Q484.HeightFull.OrbitShiftLocal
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
abbrev OrbitMarkIndex (M : I → Type) := J ⊕ ((Σ i, M i) × Bool)
variable {M : I → Type} [∀ i, Fintype (M i)] (pts : ∀ i, M i → B)

def orbitMarkFamily (R : J → B) : OrbitMarkIndex M → B
  | .inl j => R j
  | .inr (⟨i,k⟩,false) => R (.inl i) - pts i k
  | .inr (⟨i,k⟩,true) => R (.inl i) + pts i k

theorem orbitMarkFamily_local (z : Rows)
    (hz : z ∉ orbitShiftLocalBad e Q basis β p t W emb (orbitDeleted pts))
    (a : OrbitMarkIndex M) :
    let R := orbitMarkFamily pts (orbitShiftActual e Q basis β p t z) a
    R ≠ 0 ∧ emb R ≠ 0 ∧
      Real.log (max 1 ‖affineCoords W (emb R) false‖) / 2 ≤ Real.log ‖(N : K)‖⁻¹ := by
  rcases a with j | ⟨⟨i,k⟩,s⟩
  · have h0 : (0:B) ∈ orbitDeleted pts j := by cases j <;> simp [orbitDeleted]
    simpa only [orbitMarkFamily,sub_zero] using
      orbitShiftLocalLambda e Q basis β p t W emb (orbitDeleted pts) z hz j 0 h0
  · have h := (orbitShiftLocalMixed e Q basis β p t W emb pts z hz i).2 k
    cases s
    · exact h.1
    · exact h.2
end
#print axioms orbitMarkFamily_local
end Q484.Height
