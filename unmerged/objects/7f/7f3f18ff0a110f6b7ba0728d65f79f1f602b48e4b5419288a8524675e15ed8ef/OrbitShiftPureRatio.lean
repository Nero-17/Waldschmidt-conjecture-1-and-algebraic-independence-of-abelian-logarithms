import Q484.HeightFull.OrbitShiftPureSelected
import Q484.HeightFull.MarkedUnitJoint
import Q484.HeightFull.MarkedUnitRows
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
theorem orbitShiftPureRatio {F : Type} [Field F] (a : Values (F:=F) M)
    (v : F → ℝ) (hv₀ : v 0 = 0) (hv₁ : v 1 = 1)
    (z : Rows) (good : orbitShiftPureGood e Q basis β p t W emb D z)
    (C m H : ℝ) (hm : 0 ≤ m) (hH : 0 ≤ H)
    (budget : C + m * (((Fintype.card J : ℝ) + 2 * ∑ i, (Fintype.card (M i) : ℝ)) *
        log ‖(N : K)‖⁻¹) ≤ H)
    (units : let R := orbitShiftActual e Q basis β p t z
             let f := fun x : B => log (max 1 ‖affineCoords W (emb x) false‖) / 2
             ∀ i j, log (max 1 (max (v (a.Y i j)) (v ((a.Y i j)⁻¹)))) ≤
               C + m * ((∑ k, f (R k)) + (∑ k, ∑ r,
                  (f (R (.inl k) - D k r) + f (R (.inl k) + D k r)))))
    (hx : v a.X ≤ exp H) (hb : ∀ i, v (a.B i) ≤ exp H)
    (hw : ∀ i, v (a.W i) ≤ exp H) (hw' : ∀ i, v (a.W' i) ≤ exp H)
    (hu : ∀ i j, v ((a.W i - a.U i j)⁻¹) ≤ exp H) :
    ∀ j : Unit × P M, v (point True a j.1 j.2 / point True a j.1 (denom M j.1)) ≤ exp H := by
  have h := markedUnitPlace a v C m _ H hm budget
    (fun i j => ⟨_,good.2.2.1,units i j⟩)
  exact markedUnitRatioPlace a v hv₀ hv₁ H hH (fun _ => hx) (fun _ => hb)
    (fun _ => hw) (fun _ => hw') (fun _ => hu) (fun _ i j => ⟨H,le_rfl,h.1 i j,h.2 i j⟩)
#print axioms orbitShiftPureRatio
end
end Q484.Height
