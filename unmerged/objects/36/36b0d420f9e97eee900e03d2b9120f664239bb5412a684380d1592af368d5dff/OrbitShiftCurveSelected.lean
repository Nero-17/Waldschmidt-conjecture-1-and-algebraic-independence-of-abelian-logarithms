import Q484.HeightFull.OrbitShiftPureSelected
import Q484.HeightFull.MarkedCurvePoints
import Q484.HeightFull.MarkedCurveRatio
namespace Q484.Height
open Q484.Crystal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))
local notation "A" => (ZMod N × ZMod N)
variable {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
  (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
  (β : killedBy N U ≃+ ZMod N × ZMod N) (b : killedBy N B ≃+ ZMod N × ZMod N)
  (p : E →+ (I → B)) (t : U →+ B)
open MarkedProjection
variable {K : Type} [NormedField K] [DecidableEq K]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic] (emb : B →+ W.Point)
  {M : I → Type} [∀ i, Fintype (M i)] (D : ∀ i, M i → B)

open Real Q484.HeightFull
open NumberField WeierstrassCurve.Affine
theorem orbitShiftCurveSelected (sample : Finset Rows) (x : Rows) (c : ℕ)
    (bound : (sample.filter fun y => x+y ∈ orbitShiftLocalBad e Q basis β p t W emb
      (orbitDeleted D)).card ≤ c)
    {F S : Type} [Field F] [NumberField F] {T : S → Type} {L : ∀ s, T s → Type}
    (a : ∀ s, Rows → Values (F:=F) (L s))
    (v : FinitePlace F) (r H : ℝ) (hr : 0 ≤ r) (price : 4*r ≤ H)
    (data : ∀ z, orbitShiftPureGood e Q basis β p t W emb D z → ∀ s,
      let A₀ := a s z
      (∃ (g₂ g₃ : T s → F) (w : ∀ i, L s i → F)
        (h : ∀ i, (markedShort (g₂ i) (g₃ i)).Nonsingular (A₀.W i) (A₀.W' i/2))
        (k : ∀ i j, (markedShort (g₂ i) (g₃ i)).Nonsingular (A₀.U i j) (w i j/2)),
        (∀ i j, A₀.W i ≠ A₀.U i j) ∧ (∀ i j, (2:ℕ) • Point.some _ _ (k i j) ≠ 0) ∧
        ∀ u, markedCurveInputs A₀ g₂ g₃ w
          (fun i j => markedX (Point.some _ _ (h i) + Point.some _ _ (k i j)))
          (fun i j => markedX (Point.some _ _ (h i) - Point.some _ _ (k i j))) u →
          v u ≤ exp r) ∧
      v A₀.X ≤ exp H ∧ (∀ i, v (A₀.B i) ≤ exp H) ∧
      (∀ i j, v (A₀.Y i j) ≤ exp H ∧ v ((A₀.Y i j)⁻¹) ≤ exp H)) :
    (sample.filter fun y => ∃ s, ∃ j : Unit × P (L s),
      exp H < v (point True (a s (x+y)) j.1 j.2 /
        point True (a s (x+y)) j.1 (denom (L s) j.1))).card ≤ c := by
  refine le_trans (card_le_card ?_) (orbitShiftPureSelected e Q basis β p t W emb D sample x c bound)
  intro y hy
  obtain ⟨hy,s,j,hj⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨hy,fun good => ?_⟩
  obtain ⟨⟨g₂,g₃,w,h,k,hx,hn,hi⟩,hs,hb,hu⟩ := data _ good s
  have eq := MarkedCurveEquations.ofPoints (a s (x+y)) g₂ g₃ w h k hx hn
  have hc := eq.finite v r hr hi
  exact hj.not_ge (markedCurveRatioPlace (ok:=True) (a s (x+y)) (fun u => v u)
    (map_zero v) (map_one v) H (by linarith) (fun _ => hs) (fun _ => hb)
    (fun _ u h' => (hc u h').trans (Real.exp_le_exp.mpr price))
    (fun _ i l => ⟨H,le_rfl,hu i l⟩) j)
#print axioms orbitShiftCurveSelected
end
end Q484.Height
