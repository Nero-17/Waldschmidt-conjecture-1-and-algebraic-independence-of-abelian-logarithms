import Q484.Katz.Entry77GridReadout
import Q484.Katz.Entry77GridShiftValues
import Q484.Katz.Entry77JetReadout
import Q484.Katz.Entry77JetAtSingle
namespace Q484.Katz
open Q484.Crystal Q484.Height Q484.CrystalFull Q484.Height.MarkedProjection Q484.HeightFull MvPolynomial Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
variable {L K F T : Type} [Field L] [NormedField K] [CharZero K] [Field F] [Algebra L F]
  [AddCommGroup T] {d N : ℕ} [NeZero N]

open Q484.JointCrystal Q484.Height.ComplexFactor
theorem entry77GridPeriodic (h : Fin d ≃ Letter Unit) (φ : L →+* K) (σ : F →+* K)
    (compat : σ.comp (algebraMap L F) = φ)
    (U V : WeierstrassCurve K)
    (v₀ : killedBy N U.toAffine.Point ≃+ killedBy N T)
    (v₁ : killedBy N V.toAffine.Point ≃+ killedBy N T)
    (B₀ B₁ : T → K)
    (a₀ : Fin 2 → ((Fin 2 → ZMod N) ≃ killedBy N U.toAffine.Point))
    (a₁ : Fin 2 → ((Fin 2 → ZMod N) ≃ killedBy N V.toAffine.Point))
    (z₁ : ∀ i, a₁ i 0 = 0)
    (x : Multiplicative (Fin (d+1) → ZMod N)) (keep : x.toAdd ∉ entry77GridSmall h N)
    (v w : Values (F:=F) Entry77Labels)
    (g₂ g₂' : Entry77Axes → L) (a : Fin (d+1) → Q484.Height.MarkedProjection.Frame Entry77Labels L)
    (ok : Prop) (valid : ok) (Y : ∀ i, Entry77Labels i → L)
    (B : Matrix (Fin 2) (Fin 2) K)
    (g₀ g₁ : K) (ξ : Fin 2 → Fin (d+1) → Fin 2 → K)
    (q poly : MvPolynomial Entry77Vars L) (J₀ : ℕ) (P C₁ : ℝ)
    (D : Q484.CrystalFull.Frame ℂ) (D₁ D₀ : Unit → Q484.CrystalFull.Frame ℂ)
    (τ : F →+* ℂ) (E₁ E₀ : Entry77Axes → EllipticChart Entry77Labels)
    (he : ∀ j, E₁ (none,j) = E₀ (none,j))
    (grid : GridManyValues τ v (periodForms (manyPairIndex h) (manyPairPeriod h D D₁)
      (fun _ => false)) E₁ (entry77GridArg x))
    (run : ∀ t : Fin 2 → T, (∀ i, N • t i = 0) → (∀ i, t i ≠ 0) →
      Entry77JetReadout φ B U V (fun i => jetLabelPoint v₀ (t i)) (fun i => jetLabelPoint v₁ (t i))
        (B₀ ∘ t) (B₁ ∘ t) g₀ g₁ ξ q poly J₀ P C₁) :
    let y := entry77GridTurn h v₀ v₁ a₀ a₁ x
    let p₀ := fun i => a₀ i (entry77GridColumn h y.toAdd (some (),i))
    let p₁ := fun i => a₁ i (entry77GridColumn h x.toAdd (some (),i))
    GridManyValues τ w (periodForms (manyPairIndex h) (manyPairPeriod h D D₀)
      (fun _ => false)) E₀ (entry77GridArg y) →
    (∀ i, g₂ (none,i) = g₂' (none,i)) →
    (∀ i, σ (w.W (some (),i)) = affineCoords U.toAffine (p₀ i).val false + U.b₂/12) →
    (∀ i, σ (w.W' (some (),i)) = 2*affineCoords U.toAffine (p₀ i).val true +
      U.a₁*affineCoords U.toAffine (p₀ i).val false + U.a₃) →
    (∀ i, σ (w.B (some (),i)) = B₀ (v₀ (p₀ i)).val) →
    (∀ i, φ (g₂' (some (),i)) = g₀) →
    (∀ i, σ (v.W (some (),i)) = affineCoords V.toAffine (p₁ i).val false + V.b₂/12) →
    (∀ i, σ (v.W' (some (),i)) = 2*affineCoords V.toAffine (p₁ i).val true +
      V.a₁*affineCoords V.toAffine (p₁ i).val false + V.a₃) →
    (∀ i, σ (v.B (some (),i)) = B₁ (v₁ (p₁ i)).val) →
    (∀ i, φ (g₂ (some (),i)) = g₁) →
    (∀ i j, ξ i j = ![φ ((a j).z (some (),i)),φ ((a j).t (some (),i))]) →
    (∀ i (m : Fin (d+1) →₀ ℕ), m.degree ≤ J₀ →
      ‖MvPowerSeries.coeff m (entry77FixedPoint (entry77JetSeries σ v g₂ a) i)‖ ≤
        (2:ℝ)^(C₁*((m.degree:ℝ)+1))) →
    ∀ k : Fin (d+1) → ℕ, (∑ i,k i) ≤ J₀ →
    ‖σ (jetAtPoint (denom Entry77Labels) (fun i => frameManyW g₂ Y (a i)) (fun _ : Unit => q) (point ok v) () k) -
      eval₂Hom σ (fun ij => B ij.1 ij.2)
        (entry77JetTargetPoly w g₂' a (MvPolynomial.map (algebraMap L F) poly) k)‖ ≤
      (2:ℝ)^(-40*P) := by
  intro y p₀ p₁ grid'
  have eq := entry77GridShiftValues h (fun i => (a₁ i).trans v₁.toEquiv)
    (fun i => (a₀ i).trans v₀.toEquiv) D D₁ D₀ τ v w E₁ E₀ he x grid grid'
  exact entry77GridReadout h φ σ compat U V v₀ v₁ B₀ B₁ a₀ a₁ z₁ x keep v w g₂ g₂' a
    ok valid Y B g₀ g₁ ξ q poly J₀ P C₁ run eq
#print axioms entry77GridPeriodic
end
end Q484.Katz
