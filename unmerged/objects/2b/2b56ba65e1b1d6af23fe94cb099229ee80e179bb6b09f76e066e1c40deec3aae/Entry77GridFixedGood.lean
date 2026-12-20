import Q484.Katz.Entry77GridFixedBound
namespace Q484.Katz
open Q484.Crystal Q484.Height Q484.CrystalFull Q484.Height.MarkedProjection Q484.HeightFull MvPolynomial Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

variable {L K : Type} [Field L] [NormedField K] [CharZero K] [IsUltrametricDist K] {d p : ℕ}
open Q484.JointCrystal Q484.Height.ComplexFactor
theorem entry77GridFixedGood (h : Fin d ≃ Letter Unit) (φ : L →+* K)
    (g₂ : Entry77Axes → L) (a : Fin (d+1) → Q484.Height.MarkedProjection.Frame Entry77Labels L)
    (hp : p.Prime) (hπ : ‖(p:K)‖ < 1) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (N : ℕ) [NeZero N] (_ : ¬ p ∣ N)
    (F : Type) [Field F] [CharZero F] [Algebra L F] (T : Type) [AddCommGroup T] (σ : F →+* K)
    (compat : σ.comp (algebraMap L F) = φ)
    (U V : WeierstrassCurve K)
    (v₀ : killedBy N U.toAffine.Point ≃+ killedBy N T)
    (v₁ : killedBy N V.toAffine.Point ≃+ killedBy N T)
    (B₀ B₁ : T → K)
    (v w : Multiplicative (Fin (d+1) → ZMod N) → Values (F:=F) Entry77Labels)
    (g₂' : Entry77Axes → L)
    (ok : Multiplicative (Fin (d+1) → ZMod N) → Prop)
    (valid : ∀ x : Multiplicative (Fin (d+1) → ZMod N), x.toAdd ∉ entry77GridSmall h N → ok x) (Y : ∀ i, Entry77Labels i → L)
    (B : Matrix (Fin 2) (Fin 2) K)
    (g₀ g₁ : K) (ξ : Fin 2 → Fin (d+1) → Fin 2 → K)
    {I : Type} (q poly : I → MvPolynomial Entry77Vars L) (J₀ : ℕ) (P : ℝ)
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
    (fix : (∀ t, N • t = 0 → t ≠ 0 → ∀ j,
        ‖jetSectionTriple U (jetLabelPoint v₀ t) (B₀ t) (RingHom.id K) j‖ ≤ 1 / ‖(12:K)‖))
    (fixed : (∃ basis : (Fin 2 → ZMod N) ≃+ killedBy N U.toAffine.Point,
        ∀ (x : Multiplicative (Fin (d+1) → ZMod N)) (w : Values (F:=F) Entry77Labels),
        GridManyValues τ w (periodForms (manyPairIndex h) (manyPairPeriod h D D₁)
          (fun _ => false)) E₁ (entry77GridArg x) →
        let P := fun i => basis (entry77GridColumn h x.toAdd (none,i))
        (∀ i, (P i).val ≠ 0) ∧
        (∀ i, σ (w.W (none,i)) = affineCoords U.toAffine (P i).val false + U.b₂/12) ∧
        (∀ i, σ (w.W' (none,i)) = 2*affineCoords U.toAffine (P i).val true +
          U.a₁*affineCoords U.toAffine (P i).val false + U.a₃) ∧
        (∀ i, σ (w.B (none,i)) = B₀ (v₀ (P i)).val))),
    ∃ shift : Equiv.Perm (Multiplicative (Fin (d+1) → ZMod N)),
      ∀ u (x : Multiplicative (Fin (d+1) → ZMod N)), x.toAdd ∉ entry77GridSmall h N → ∀ k : Fin (d+1) → ℕ, (∑ i,k i) ≤ J₀ →
    ‖σ (jetAtPoint (denom Entry77Labels) (fun i => frameManyW g₂ Y (a i)) q (point (ok x) (v x)) u k) -
      eval₂Hom σ (fun ij => B ij.1 ij.2)
        (entry77JetTargetPoly (w (shift x)) g₂' a (MvPolynomial.map (algebraMap L F) (poly u)) k)‖ ≤
      (2:ℝ)^(-40*P) := by

  obtain ⟨C₁,hC₁,uniform⟩ := entry77GridFixedBound h φ g₂ a hp hπ
  refine ⟨C₁,hC₁,?_⟩
  intro N _ hn F _ _ _ T _ σ compat U V v₀ v₁ B₀ B₁ v w g₂' ok valid Y B g₀ g₁ ξ I
    q poly J₀ P D D₁ D₀ τ E₁ E₀ he m₀ m₁ grid₁ grid₀ run hg hg₀ hg₁ hξ fix fixed
  exact entry77GridGood h φ σ compat U V v₀ v₁ B₀ B₁ v w g₂ g₂' a ok valid Y B g₀ g₁ ξ
    q poly J₀ P C₁ D D₁ D₀ τ E₁ E₀ he m₀ m₁ grid₁ grid₀ run hg hg₀ hg₁ hξ
    (fun x keep i m _ => uniform N hn F σ compat T U v₀ B₀ fix D D₁ τ E₁ fixed v grid₁ x keep i m)
#print axioms entry77GridFixedGood
end
end Q484.Katz
