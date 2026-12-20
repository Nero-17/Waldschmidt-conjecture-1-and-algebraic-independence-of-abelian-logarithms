import Q484.Katz.Entry77GridPeriodic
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
def Entry77GridModel (h : Fin d ≃ Letter Unit) (σ : F →+* K) (U : WeierstrassCurve K)
    (f : killedBy N U.toAffine.Point ≃+ killedBy N T) (b : T → K)
    (D : Q484.CrystalFull.Frame ℂ) (M : Unit → Q484.CrystalFull.Frame ℂ)
    (τ : F →+* ℂ) (E : Entry77Axes → EllipticChart Entry77Labels)
    (e : (Fin 2 → ZMod N) ≃+ killedBy N U.toAffine.Point) : Prop :=
  ∀ (x : Multiplicative (Fin (d+1) → ZMod N)) (w : Values (F:=F) Entry77Labels),
    GridManyValues τ w (periodForms (manyPairIndex h) (manyPairPeriod h D M)
      (fun _ => false)) E (entry77GridArg x) →
    let p := fun i => e (entry77GridColumn h x.toAdd (some (),i))
    (∀ i, σ (w.W (some (),i)) = affineCoords U.toAffine (p i).val false + U.b₂/12) ∧
    (∀ i, σ (w.W' (some (),i)) = 2*affineCoords U.toAffine (p i).val true +
      U.a₁*affineCoords U.toAffine (p i).val false + U.a₃) ∧
    (∀ i, σ (w.B (some (),i)) = b (f (p i)).val)

theorem entry77GridModels (h : Fin d ≃ Letter Unit) (φ : L →+* K) (σ : F →+* K)
    (compat : σ.comp (algebraMap L F) = φ)
    (U V : WeierstrassCurve K)
    (v₀ : killedBy N U.toAffine.Point ≃+ killedBy N T)
    (v₁ : killedBy N V.toAffine.Point ≃+ killedBy N T)
    (B₀ B₁ : T → K)
    (e₀ : (Fin 2 → ZMod N) ≃+ killedBy N U.toAffine.Point)
    (e₁ : (Fin 2 → ZMod N) ≃+ killedBy N V.toAffine.Point)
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
    (m₀ : Entry77GridModel h σ U v₀ B₀ D D₀ τ E₀ e₀)
    (m₁ : Entry77GridModel h σ V v₁ B₁ D D₁ τ E₁ e₁)
    (grid : GridManyValues τ v (periodForms (manyPairIndex h) (manyPairPeriod h D D₁)
      (fun _ => false)) E₁ (entry77GridArg x))
    (run : ∀ t : Fin 2 → T, (∀ i, N • t i = 0) → (∀ i, t i ≠ 0) →
      Entry77JetReadout φ B U V (fun i => jetLabelPoint v₀ (t i)) (fun i => jetLabelPoint v₁ (t i))
        (B₀ ∘ t) (B₁ ∘ t) g₀ g₁ ξ q poly J₀ P C₁) :
    let y := entry77GridTurn h v₀ v₁ (fun _ => e₀.toEquiv) (fun _ => e₁.toEquiv) x
    GridManyValues τ w (periodForms (manyPairIndex h) (manyPairPeriod h D D₀)
      (fun _ => false)) E₀ (entry77GridArg y) →
    (∀ i, g₂ (none,i) = g₂' (none,i)) →
    (∀ i, φ (g₂' (some (),i)) = g₀) →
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
  intro y grid' hg hg₀ hg₁
  obtain ⟨x₀,y₀,b₀⟩ := m₀ y w grid'
  obtain ⟨x₁,y₁,b₁⟩ := m₁ x v grid
  exact entry77GridPeriodic h φ σ compat U V v₀ v₁ B₀ B₁ (fun _ => e₀.toEquiv) (fun _ => e₁.toEquiv)
    (fun _ => map_zero e₁) x keep v w g₂ g₂' a ok valid Y B g₀ g₁ ξ q poly J₀ P C₁
    D D₁ D₀ τ E₁ E₀ he grid run grid' hg x₀ y₀ b₀ hg₀ x₁ y₁ b₁ hg₁
#print axioms entry77GridModels
end
end Q484.Katz
