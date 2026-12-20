import Q484.Katz.Entry77GridBasis
import Q484.Katz.Entry77GridShiftColumn
namespace Q484.Katz
open Q484.Height Q484.JointCrystal Q484.Height.ComplexFactor Q484.Mixed Q484.Height.MarkedProjection
open Q484.CrystalFull Q484.Crystal Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem entry77GridDivided {N : ℕ} [NeZero N] (V : Frame ℂ) (Λ : ℤ × ℤ →+ ℂ)
    (ha : Λ (1,0) = 2 * Real.pi * Complex.I * V⁻¹ 0 0)
    (hb : Λ (0,1) = 2 * Real.pi * Complex.I * V⁻¹ 0 1) (t : Fin 2 → ZMod N) :
    entry77GridPairValue V 0 t = (N : ℚ)⁻¹ • Λ ((t 0).val,(t 1).val) := by
  have eq : (((t 0).val : ℤ),((t 1).val : ℤ)) =
      (t 0).val • ((1,0) : ℤ × ℤ) + (t 1).val • ((0,1) : ℤ × ℤ) := by
    ext <;> simp [nsmul_eq_mul]
  rw [eq,map_add,map_nsmul,map_nsmul,ha,hb,Rat.smul_def,entry77GridPairValue,Fin.sum_univ_two]
  simp only [nsmul_eq_mul,Rat.cast_inv,Rat.cast_natCast]
  ring

variable {L F K : Type} [Field L] [Field F] [Field K] [CharZero K]
    [Algebra L F] [Algebra F ℂ] [Algebra F K] [DecidableEq F] [DecidableEq K]
    (W : WeierstrassCurve.Affine L)
variable (U : WeierstrassCurve K) [U.IsElliptic] [(((W.baseChange F).baseChange K)).IsElliptic]
    (h1 : (((W.baseChange F).baseChange K)).a₁ = 0) (h2 : (((W.baseChange F).baseChange K)).a₂ = 0) (h3 : (((W.baseChange F).baseChange K)).a₃ = 0)
    (h4 : (((W.baseChange F).baseChange K)).a₄ = -U.c₄/48) (h6 : (((W.baseChange F).baseChange K)).a₆ = -U.c₆/864)
    (π : ℂ →+ (((W.baseChange F).baseChange ℂ)).Point) (Λ : ℤ × ℤ →+ ℂ)
    (sur : Function.Surjective π) (inj : Function.Injective Λ)
    (ker : ∀ z, π z = 0 ↔ ∃ a, Λ a = z)
    (N : ℕ) [NeZero N]
    (ha : Nat.card (killedBy N (W.baseChange F).Point) = N ^ 2)
    (hk : Nat.card (killedBy N U.toAffine.Point) = N ^ 2)

include h1 h2 h3 h4 h6 sur inj ker ha hk in
theorem entry77GridBasisColumn {d : ℕ} (h : Fin d ≃ Letter Unit)
    (A : Frame ℂ) (V : Unit → Frame ℂ)
    (hΛ₀ : Λ (1,0) = 2 * Real.pi * Complex.I * (V ())⁻¹ 0 0)
    (hΛ₁ : Λ (0,1) = 2 * Real.pi * Complex.I * (V ())⁻¹ 0 1)
    (E : Entry77Axes → EllipticChart Entry77Labels)
    (aff : ∀ i z, (E (some (),i)).S z ≠ 0 → ∃ h,
      π z = .some ((E (some (),i)).X z) ((E (some (),i)).Y z/2) h) :
    ∃ e : (Fin 2 → ZMod N) ≃+ killedBy N U.toAffine.Point,
      ∀ (x : Multiplicative (Fin (d+1) → ZMod N)) (w : Values (F:=F) Entry77Labels),
      GridManyValues (algebraMap F ℂ) w (periodForms (manyPairIndex h) (manyPairPeriod h A V)
        (fun _ => false)) E (entry77GridArg x) →
      let P := fun i => (e (entry77GridColumn h x.toAdd (some (),i))).val
      (∀ i, algebraMap F K (w.W (some (),i)) = affineCoords U.toAffine (P i) false + U.b₂/12) ∧
      (∀ i, algebraMap F K (w.W' (some (),i)) = 2*affineCoords U.toAffine (P i) true +
        U.a₁*affineCoords U.toAffine (P i) false + U.a₃) := by
  obtain ⟨e,he⟩ := entry77GridBasis W U h1 h2 h3 h4 h6 π Λ sur inj ker N ha hk
  refine ⟨e,?_⟩
  intro x w grid P
  apply entry77GridAffine (algebraMap F ℂ) (algebraMap F K) U _ h1 h2 h3 h4 h6 grid
    (fun _ => π) aff P
  intro i
  have hz := (entry77GridShiftColumn h A V x (some (),i)).1.trans
    (entry77GridDivided (V ()) Λ hΛ₀ hΛ₁ _)
  have hn : entry77GridColumn h x.toAdd (some (),i) ≠ 0 := by
    intro ht
    obtain ⟨_,hc⟩ := aff i _ (grid.regular (some (),i))
    rw [ht] at hz
    have hz0 : (N : ℚ)⁻¹ • Λ (((0 : Fin 2 → ZMod N) 0).val,
        ((0 : Fin 2 → ZMod N) 1).val) = 0 := by
      simp only [Pi.zero_apply,ZMod.val_zero,Nat.cast_zero]
      change (N : ℚ)⁻¹ • Λ (0 : ℤ × ℤ) = 0
      rw [map_zero,smul_zero]
    have bad := ((congrArg π (hz.trans hz0)).trans (map_zero π)).symm.trans hc
    cases bad
  rw [hz]
  exact he _ hn
#print axioms entry77GridBasisColumn
end Q484.Katz



