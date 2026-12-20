import Q484.Katz.Entry77JetPairActual
import Q484.Katz.Entry77JetFixedMatch
import Q484.Katz.Entry77JetPointMovingTarget
namespace Q484.Katz
open Q484.Crystal Q484.Height Q484.CrystalFull Q484.Height.MarkedProjection Q484.HeightFull MvPolynomial Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {L K : Type} [Field L] [NormedField K] [CharZero K]
def Entry77JetReadout (φ : L →+* K) {d : ℕ} 
    (B : Matrix (Fin 2) (Fin 2) K) (U₀ V₁ : WeierstrassCurve K)
    (P₀ : Fin 2 → U₀.toAffine.Point) (P₁ : Fin 2 → V₁.toAffine.Point)
    (b₀ b₁ : Fin 2 → K) (g₀ g₁ : K) (ξ : Fin 2 → Fin d → Fin 2 → K)
    (q poly : MvPolynomial Entry77Vars L) (J₀ : ℕ) (P C₁ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [Algebra L F] (σ : F →+* K), σ.comp (algebraMap L F) = φ →
  ∀ (v w : Values (F:=F) Entry77Labels) (g₂ g₂' : Entry77Axes → L)
    (a : Fin d → Frame Entry77Labels L)
    (ok : Prop) (_ : ok) (Y : ∀ i, Entry77Labels i → L) (k : Fin d → ℕ)
    (hx : σ v.X = σ w.X)
    (hw : ∀ i, σ (v.W (none,i)) = σ (w.W (none,i)))
    (hw' : ∀ i, σ (v.W' (none,i)) = σ (w.W' (none,i)))
    (hb : ∀ i, σ (v.B (none,i)) = σ (w.B (none,i)))
    (hg : ∀ i, g₂ (none,i) = g₂' (none,i))
    (hx₀ : ∀ i, σ (w.W (some (),i)) = affineCoords U₀.toAffine (P₀ i) false + U₀.b₂/12)
    (hy₀ : ∀ i, σ (w.W' (some (),i)) = 2*affineCoords U₀.toAffine (P₀ i) true +
      U₀.a₁*affineCoords U₀.toAffine (P₀ i) false + U₀.a₃)
    (hb₀ : ∀ i, σ (w.B (some (),i)) = b₀ i)
    (hg₀ : ∀ i, σ (algebraMap L F (g₂' (some (),i))) = g₀)
    (hx₁ : ∀ i, σ (v.W (some (),i)) = affineCoords V₁.toAffine (P₁ i) false + V₁.b₂/12)
    (hy₁ : ∀ i, σ (v.W' (some (),i)) = 2*affineCoords V₁.toAffine (P₁ i) true +
      V₁.a₁*affineCoords V₁.toAffine (P₁ i) false + V₁.a₃)
    (hb₁ : ∀ i, σ (v.B (some (),i)) = b₁ i)
    (hg₁ : ∀ i, σ (algebraMap L F (g₂ (some (),i))) = g₁)
    (hξ : ∀ i j, ξ i j = ![σ (algebraMap L F ((a j).z (some (),i))),
      σ (algebraMap L F ((a j).t (some (),i)))])
    (hfixed : ∀ i (d' : Fin d →₀ ℕ), d'.degree ≤ J₀ →
      ‖MvPowerSeries.coeff d' (entry77FixedPoint (entry77JetSeries σ v g₂ a) i)‖ ≤
        (2:ℝ)^(C₁*((d'.degree:ℝ)+1)))
    (hk : (Finsupp.equivFunOnFinite.symm k).degree ≤ J₀),
    ‖σ (jetAtPoint (denom Entry77Labels) (fun i => frameManyW g₂ Y (a i)) (fun _ : Unit => q) (point ok v) () k) -
      eval₂Hom σ (fun ij => B ij.1 ij.2)
        (entry77JetTargetPoly w g₂' a (MvPolynomial.map (algebraMap L F) poly) k)‖ ≤
      (2:ℝ)^(-40*P)

theorem entry77JetReadout (φ : L →+* K) {d : ℕ}
    (B : Matrix (Fin 2) (Fin 2) K) (U₀ V₁ : WeierstrassCurve K)
    (P₀ : Fin 2 → U₀.toAffine.Point) (P₁ : Fin 2 → V₁.toAffine.Point)
    (b₀ b₁ : Fin 2 → K) (g₀ g₁ : K) (ξ : Fin 2 → Fin d → Fin 2 → K)
    (q poly : MvPolynomial Entry77Vars L) (J₀ : ℕ) (P C₁ : ℝ)
    (bound : ∀ X Y : Entry77Vars → MvPowerSeries (Fin d) K,
      entry77FixedPoint X = entry77FixedPoint Y →
      entry77MovingPoint X = jetPointFamily (fun t : Fin 2 × Fin 3 =>
        jetSectionTriple V₁ (P₁ t.1) (b₁ t.1) (RingHom.id K) t.2) (fun _ => g₁/2) ξ →
      entry77MovingPoint Y = jetPointFamily (fun t : Fin 2 × Fin 3 =>
        jetSectionTriple U₀ (P₀ t.1) (b₀ t.1) (RingHom.id K) t.2) (fun _ => g₀/2)
        (fun i j => B *ᵥ ξ i j) →
      (∀ i (d' : Fin d →₀ ℕ), d'.degree ≤ J₀ →
        ‖MvPowerSeries.coeff d' (entry77FixedPoint X i)‖ ≤ (2:ℝ)^(C₁*((d'.degree:ℝ)+1))) →
      ∀ j : Fin d →₀ ℕ, j.degree ≤ J₀ →
      ‖MvPowerSeries.coeff j (eval₂Hom (MvPowerSeries.C.comp φ) X (rename entry77JetRename q)) -
        MvPowerSeries.coeff j (eval₂Hom (MvPowerSeries.C.comp φ) Y poly)‖ ≤ (2:ℝ)^(-40*P)) :
    Entry77JetReadout φ B U₀ V₁ P₀ P₁ b₀ b₁ g₀ g₁ ξ q poly J₀ P C₁ := by
  intro F ff alg σ compat v w g₂ g₂' a ok h Y k hx hw hw' hb hg hx₀ hy₀ hb₀ hg₀ hx₁ hy₁ hb₁ hg₁ hξ hfixed hk
  rw [norm_sub_rev]
  exact entry77JetPairActual σ φ compat v w g₂ g₂' a B h Y (fun _ : Unit => q) () poly k P
    U₀ V₁ P₀ P₁ b₀ b₁ g₀ g₁ ξ hx hw hw' hb hg hx₀ hy₀ hb₀ hg₀ hx₁ hy₁ hb₁ hg₁ hξ J₀ C₁ hfixed hk bound
#print axioms entry77JetReadout
end
end Q484.Katz
