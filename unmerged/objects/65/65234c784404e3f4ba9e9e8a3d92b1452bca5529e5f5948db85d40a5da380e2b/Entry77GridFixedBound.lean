import Q484.Katz.Entry77GridGood
import Q484.Katz.Entry77FixedSeriesGrid
namespace Q484.Katz
open Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Mixed Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {L K : Type} [Field L] [NormedField K] [CharZero K] [IsUltrametricDist K] {d p : ℕ}

theorem entry77GridFixedBound (h : Fin d ≃ Letter Unit) (φ : L →+* K)
    (g₂ : Entry77Axes → L) (a : Fin (d+1) → Q484.Height.MarkedProjection.Frame Entry77Labels L)
    (hp : p.Prime) (hπ : ‖(p:K)‖ < 1) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (N : ℕ) [NeZero N], ¬ p ∣ N →
    ∀ (F : Type) [Field F] [CharZero F] [Algebra L F] (σ : F →+* K), σ.comp (algebraMap L F) = φ →
    ∀ (T : Type) [AddCommGroup T] (U : WeierstrassCurve K)
      (v₀ : killedBy N U.toAffine.Point ≃+ killedBy N T) (B₀ : T → K),
      (∀ t, N • t = 0 → t ≠ 0 → ∀ j,
        ‖jetSectionTriple U (jetLabelPoint v₀ t) (B₀ t) (RingHom.id K) j‖ ≤ 1 / ‖(12:K)‖) →
    ∀ (D : Q484.CrystalFull.Frame ℂ) (D₁ : Unit → Q484.CrystalFull.Frame ℂ)
      (τ : F →+* ℂ) (E₁ : Entry77Axes → EllipticChart Entry77Labels),
      (∃ basis : (Fin 2 → ZMod N) ≃+ killedBy N U.toAffine.Point,
        ∀ (x : Multiplicative (Fin (d+1) → ZMod N)) (w : Values (F:=F) Entry77Labels),
        GridManyValues τ w (periodForms (manyPairIndex h) (manyPairPeriod h D D₁)
          (fun _ => false)) E₁ (entry77GridArg x) →
        let P := fun i => basis (entry77GridColumn h x.toAdd (none,i))
        (∀ i, (P i).val ≠ 0) ∧
        (∀ i, σ (w.W (none,i)) = affineCoords U.toAffine (P i).val false + U.b₂/12) ∧
        (∀ i, σ (w.W' (none,i)) = 2*affineCoords U.toAffine (P i).val true +
          U.a₁*affineCoords U.toAffine (P i).val false + U.a₃) ∧
        (∀ i, σ (w.B (none,i)) = B₀ (v₀ (P i)).val)) →
    ∀ (v : Multiplicative (Fin (d+1) → ZMod N) → Values (F:=F) Entry77Labels),
      (∀ x : Multiplicative (Fin (d+1) → ZMod N), x.toAdd ∉ entry77GridSmall h N →
        GridManyValues τ (v x) (periodForms (manyPairIndex h) (manyPairPeriod h D D₁)
          (fun _ => false)) E₁ (entry77GridArg x)) →
    ∀ x : Multiplicative (Fin (d+1) → ZMod N), x.toAdd ∉ entry77GridSmall h N →
      ∀ i (m : Fin (d+1) →₀ ℕ),
      ‖MvPowerSeries.coeff m (entry77FixedPoint (entry77JetSeries σ (v x) g₂ a) i)‖ ≤
        (2:ℝ)^(C₁*((m.degree:ℝ)+1)) := by
  obtain ⟨C,hC,run⟩ := entry77FixedSeriesUniform φ g₂ a (le_max_left 1 (1 / ‖(12:K)‖))
  refine ⟨C,hC,?_⟩
  intro N _ hn F _ _ _ σ compat T _ U v₀ B₀ fix D D₁ τ E₁ fixed v grid x keep
  obtain ⟨basis,read⟩ := fixed
  obtain ⟨np,hw,hw',hb⟩ := read x (v x) (grid x keep)
  let P := fun i => basis (entry77GridColumn h x.toAdd (none,i))
  have hx := entry77GridScalar h D D₁ τ σ (v x) E₁ (residuePoint x.toAdd) (grid x keep) hp hπ hn
  have bound (i : Fin 2) (j : Fin 3) :
      ‖jetSectionTriple U (P i).val (B₀ (v₀ (P i)).val) (RingHom.id K) j‖ ≤
        max 1 (1 / ‖(12:K)‖) := by
    have nt : (v₀ (P i)).val ≠ 0 := by
      intro he
      exact np i (congrArg Subtype.val (v₀.injective ((Subtype.ext he : v₀ (P i) = 0).trans
        (map_zero v₀).symm)))
    have hh := fix _ (v₀ (P i)).property nt j
    rw [jetLabelPoint_val v₀ _ (v₀ (P i)).property,v₀.symm_apply_apply] at hh
    exact hh.trans (le_max_right _ _)
  refine run F σ (v x) (fun z => DFunLike.congr_fun compat z) (hx.trans (le_max_left _ _)) ?_ ?_ ?_
  · intro i
    rw [hw]
    exact bound i 0
  · intro i
    rw [hw']
    exact bound i 1
  · intro i
    rw [hb]
    exact bound i 2
#print axioms entry77GridFixedBound
end Q484.Katz
