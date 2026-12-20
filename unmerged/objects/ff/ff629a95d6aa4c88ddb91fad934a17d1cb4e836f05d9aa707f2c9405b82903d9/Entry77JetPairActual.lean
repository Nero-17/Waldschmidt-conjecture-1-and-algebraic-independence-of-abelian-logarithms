import Q484.Katz.Entry77JetPair
import Q484.Katz.Entry77JetFixedMatch
import Q484.Katz.Entry77JetPointMovingTarget
namespace Q484.Katz
open Q484.Crystal Q484.Height Q484.CrystalFull Q484.Height.MarkedProjection Q484.HeightFull MvPolynomial Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {L F K U : Type} [Field L] [Field F] [NormedField K] [CharZero K]
    [Algebra L F] {d : ℕ}
    (σ : F →+* K) (φ : L →+* K) (compat : σ.comp (algebraMap L F) = φ)
    (v w : Values (F:=F) Entry77Labels)
    (g₂ g₂' : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L)
    (B : Matrix (Fin 2) (Fin 2) K)
include compat in
theorem entry77JetPairActual {ok : Prop} (h : ok) (Y : ∀ i, Entry77Labels i → L)
    (q : U → MvPolynomial Entry77Vars L) (u : U)
    (poly : MvPolynomial Entry77Vars L) (k : Fin d → ℕ) (P : ℝ)
    (U₀ V₁ : WeierstrassCurve K) (P₀ : Fin 2 → U₀.toAffine.Point)
    (P₁ : Fin 2 → V₁.toAffine.Point) (b₀ b₁ : Fin 2 → K)
    (g₀ g₁ : K) (ξ : Fin 2 → Fin d → Fin 2 → K)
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
    (J₀ : ℕ) (C₁ : ℝ)
    (hfixed : ∀ i (d' : Fin d →₀ ℕ), d'.degree ≤ J₀ →
      ‖MvPowerSeries.coeff d' (entry77FixedPoint (entry77JetSeries σ v g₂ a) i)‖ ≤
        (2:ℝ)^(C₁*((d'.degree:ℝ)+1)))
    (hk : (Finsupp.equivFunOnFinite.symm k).degree ≤ J₀)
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
      ‖MvPowerSeries.coeff j (eval₂Hom (MvPowerSeries.C.comp φ) X (rename entry77JetRename (q u))) -
        MvPowerSeries.coeff j (eval₂Hom (MvPowerSeries.C.comp φ) Y poly)‖ ≤ (2:ℝ)^(-40*P)) :
    ‖eval₂Hom σ (fun ij => B ij.1 ij.2)
        (entry77JetTargetPoly w g₂' a (MvPolynomial.map (algebraMap L F) poly) k) -
      σ (jetAtPoint (denom Entry77Labels) (fun i => frameManyW g₂ Y (a i)) q (point ok v) u k)‖ ≤
      (2:ℝ)^(-40*P) := by
  exact entry77JetPair σ φ compat v w g₂ g₂' a B h Y q u poly k P
    (bound _ _ (entry77JetFixedMatch σ v w g₂ g₂' a B hx hw hw' hb hg)
      (entry77JetPoint_moving σ v g₂ a V₁ P₁ b₁ g₁ ξ hx₁ hy₁ hb₁ hg₁ hξ)
      (entry77JetPoint_target σ w g₂' a B U₀ P₀ b₀ g₀ ξ hx₀ hy₀ hb₀ hg₀ hξ)
      hfixed _ hk)
#print axioms entry77JetPairActual
end
end Q484.Katz
