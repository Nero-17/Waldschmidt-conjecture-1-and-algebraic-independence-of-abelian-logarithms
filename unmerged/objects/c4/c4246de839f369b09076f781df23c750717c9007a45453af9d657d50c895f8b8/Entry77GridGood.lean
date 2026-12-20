import Q484.Katz.Entry77GridModels
import Q484.Katz.Entry77GridKeep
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
theorem entry77GridGood (h : Fin d ≃ Letter Unit) (φ : L →+* K) (σ : F →+* K)
    (compat : σ.comp (algebraMap L F) = φ)
    (U V : WeierstrassCurve K)
    (v₀ : killedBy N U.toAffine.Point ≃+ killedBy N T)
    (v₁ : killedBy N V.toAffine.Point ≃+ killedBy N T)
    (B₀ B₁ : T → K)
    (v w : Multiplicative (Fin (d+1) → ZMod N) → Values (F:=F) Entry77Labels)
    (g₂ g₂' : Entry77Axes → L) (a : Fin (d+1) → Q484.Height.MarkedProjection.Frame Entry77Labels L)
    (ok : Multiplicative (Fin (d+1) → ZMod N) → Prop)
    (valid : ∀ x : Multiplicative (Fin (d+1) → ZMod N), x.toAdd ∉ entry77GridSmall h N → ok x) (Y : ∀ i, Entry77Labels i → L)
    (B : Matrix (Fin 2) (Fin 2) K)
    (g₀ g₁ : K) (ξ : Fin 2 → Fin (d+1) → Fin 2 → K)
    {I : Type} (q poly : I → MvPolynomial Entry77Vars L) (J₀ : ℕ) (P C₁ : ℝ)
    (D : Q484.CrystalFull.Frame ℂ) (D₁ D₀ : Unit → Q484.CrystalFull.Frame ℂ)
    (τ : F →+* ℂ) (E₁ E₀ : Entry77Axes → EllipticChart Entry77Labels)
    (he : ∀ j, E₁ (none,j) = E₀ (none,j))
    (m₀ : ∃ e₀, Entry77GridModel h σ U v₀ B₀ D D₀ τ E₀ e₀)
    (m₁ : ∃ e₁, Entry77GridModel h σ V v₁ B₁ D D₁ τ E₁ e₁)
    (grid₁ : ∀ x : Multiplicative (Fin (d+1) → ZMod N), x.toAdd ∉ entry77GridSmall h N →
      GridManyValues τ (v x) (periodForms (manyPairIndex h) (manyPairPeriod h D D₁)
        (fun _ => false)) E₁ (entry77GridArg x))
    (grid₀ : ∀ x : Multiplicative (Fin (d+1) → ZMod N), x.toAdd ∉ entry77GridSmall h N →
      GridManyValues τ (w x) (periodForms (manyPairIndex h) (manyPairPeriod h D D₀)
        (fun _ => false)) E₀ (entry77GridArg x))
    (run : ∀ t : Fin 2 → T, (∀ i, N • t i = 0) → (∀ i, t i ≠ 0) → ∀ u,
      Entry77JetReadout φ B U V (fun i => jetLabelPoint v₀ (t i)) (fun i => jetLabelPoint v₁ (t i))
        (B₀ ∘ t) (B₁ ∘ t) g₀ g₁ ξ (q u) (poly u) J₀ P C₁)
    (hg : ∀ i, g₂ (none,i) = g₂' (none,i))
    (hg₀ : ∀ i, φ (g₂' (some (),i)) = g₀)
    (hg₁ : ∀ i, φ (g₂ (some (),i)) = g₁)
    (hξ : ∀ i j, ξ i j = ![φ ((a j).z (some (),i)),φ ((a j).t (some (),i))])
    (fixed : ∀ x : Multiplicative (Fin (d+1) → ZMod N), x.toAdd ∉ entry77GridSmall h N →
      ∀ i (m : Fin (d+1) →₀ ℕ), m.degree ≤ J₀ →
      ‖MvPowerSeries.coeff m (entry77FixedPoint (entry77JetSeries σ (v x) g₂ a) i)‖ ≤
        (2:ℝ)^(C₁*((m.degree:ℝ)+1))) :
    ∃ shift : Equiv.Perm (Multiplicative (Fin (d+1) → ZMod N)),
      ∀ u (x : Multiplicative (Fin (d+1) → ZMod N)), x.toAdd ∉ entry77GridSmall h N → ∀ k : Fin (d+1) → ℕ, (∑ i,k i) ≤ J₀ →
    ‖σ (jetAtPoint (denom Entry77Labels) (fun i => frameManyW g₂ Y (a i)) q (point (ok x) (v x)) u k) -
      eval₂Hom σ (fun ij => B ij.1 ij.2)
        (entry77JetTargetPoly (w (shift x)) g₂' a (MvPolynomial.map (algebraMap L F) (poly u)) k)‖ ≤
      (2:ℝ)^(-40*P) := by
  obtain ⟨e₀,h₀⟩ := m₀
  obtain ⟨e₁,h₁⟩ := m₁
  let shift := entry77GridTurn h v₀ v₁ (fun _ => e₀.toEquiv) (fun _ => e₁.toEquiv)
  refine ⟨shift,?_⟩
  intro u x keep k hk
  have hy := entry77GridKeep h v₀ v₁ (fun _ => e₀.toEquiv) (fun _ => e₁.toEquiv)
    (fun _ => map_zero e₀) (fun _ => map_zero e₁) x keep
  exact entry77GridModels h φ σ compat U V v₀ v₁ B₀ B₁ e₀ e₁ x keep (v x) (w (shift x))
    g₂ g₂' a (ok x) (valid x keep) Y B g₀ g₁ ξ (q u) (poly u) J₀ P C₁ D D₁ D₀ τ E₁ E₀ he
    h₀ h₁ (grid₁ x keep) (fun t ht nt => run t ht nt u) (grid₀ _ hy) hg hg₀ hg₁ hξ
    (fixed x keep) k hk
#print axioms entry77GridGood
end
end Q484.Katz
