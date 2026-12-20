import Q484.Katz.Entry77GridLinked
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

theorem entry77GridReadout (h : Fin d ≃ Letter Unit) (φ : L →+* K) (σ : F →+* K)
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
    (run : ∀ t : Fin 2 → T, (∀ i, N • t i = 0) → (∀ i, t i ≠ 0) →
      Entry77JetReadout φ B U V (fun i => jetLabelPoint v₀ (t i)) (fun i => jetLabelPoint v₁ (t i))
        (B₀ ∘ t) (B₁ ∘ t) g₀ g₁ ξ q poly J₀ P C₁) :
    let y := entry77GridTurn h v₀ v₁ a₀ a₁ x
    let p₀ := fun i => a₀ i (entry77GridColumn h y.toAdd (some (),i))
    let p₁ := fun i => a₁ i (entry77GridColumn h x.toAdd (some (),i))
    (v.X = w.X ∧ ∀ i, v.W (none,i) = w.W (none,i) ∧ v.W' (none,i) = w.W' (none,i) ∧
      v.B (none,i) = w.B (none,i)) →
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
  intro y p₀ p₁ he hg hx₀ hy₀ hb₀ hg₀ hx₁ hy₁ hb₁ hg₁ hξ fixed k hk
  obtain ⟨t,ht,nt,e₀,e₁⟩ := entry77GridLinked h v₀ v₁ a₀ a₁ z₁ x keep
  have eq₀ (i) : (v₀ (p₀ i)).val = t i := by
    have hp : p₀ i = v₀.symm ⟨t i,ht i⟩ := Subtype.ext ((e₀ i).symm.trans (jetLabelPoint_val _ _ (ht i)))
    rw [hp,AddEquiv.apply_symm_apply]
  have eq₁ (i) : (v₁ (p₁ i)).val = t i := by
    have hp : p₁ i = v₁.symm ⟨t i,ht i⟩ := Subtype.ext ((e₁ i).symm.trans (jetLabelPoint_val _ _ (ht i)))
    rw [hp,AddEquiv.apply_symm_apply]
  have eqφ (l : L) : σ (algebraMap L F l) = φ l := DFunLike.congr_fun compat l
  refine run t ht nt F σ compat v w g₂ g₂' a ok valid Y k (congrArg σ he.1)
    (fun i => congrArg σ (he.2 i).1) (fun i => congrArg σ (he.2 i).2.1)
    (fun i => congrArg σ (he.2 i).2.2) hg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fixed ?_
  · intro i; dsimp only; rw [e₀]; exact hx₀ i
  · intro i; dsimp only; rw [e₀]; exact hy₀ i
  · intro i; exact (hb₀ i).trans (congrArg B₀ (eq₀ i))
  · intro i; rw [eqφ]; exact hg₀ i
  · intro i; dsimp only; rw [e₁]; exact hx₁ i
  · intro i; dsimp only; rw [e₁]; exact hy₁ i
  · intro i; exact (hb₁ i).trans (congrArg B₁ (eq₁ i))
  · intro i; rw [eqφ]; exact hg₁ i
  · intro i j; rw [eqφ,eqφ]; exact hξ i j
  · rw [entry77JetIndexDegree]; exact hk
#print axioms entry77GridReadout
end
end Q484.Katz
