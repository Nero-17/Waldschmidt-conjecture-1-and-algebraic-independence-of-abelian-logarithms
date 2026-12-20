import Q484.HeightFull.MarkedArchGrid
import Q484.HeightFull.MarkedArchCurveX
import Q484.HeightFull.MarkedArchRatioCombine
namespace Q484.HeightFull
open Q484.Height Q484.Crystal Q484.Height.MarkedProjection Real WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
variable {L I T : Type} [Field L] [NumberField L] [AddCommGroup T] {K : I → Type}
  [LinearOrder I] [Fintype I] [∀ i, Fintype (Labels K i)]
local notation "Idx" => (I ⊕ (Bool × Fin 2))
open NumberField Q484.Local Q484.Height.MarkedUnit

theorem markedArchFixed (g₂ g₃ : L) (u t : ∀ i, Labels K i → L)
    (projC : ℂ →+ T) (Λ quasi : ℤ × ℤ →+ ℂ) (hinj : Function.Injective Λ)
    (exactness : ∀ w, projC w = 0 ↔ ∃ a, Λ a = w)
    (ω₁ ω₂ : ℂ) (period_eq : ∀ k, Λ k = k.1 * ω₁ + k.2 * ω₂)
    (span : ∀ z : ℂ, ∃ a b : ℝ, z = a * ω₁ + b * ω₂)
    (M : Set ℂ) (hM : IsCompact M) (cover : ∀ t, ∃ z ∈ M, projC z = t) (S U : ℂ → ℂ)
    (h : SigmaPeriods S Λ quasi) (hU : Continuous U) (hz : ∀ z, S z = 0 → projC z = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ H : ℝ, 1 ≤ H →
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
    {N d : ℕ} [NeZero N] (idx : Fin d ≃ Col I (PairIndex I))
      {Z E : Type} [AddCommGroup Z] [AddCommGroup E] (Q : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
      (β : killedBy N E ≃+ ZMod N × ZMod N)
      (base : Z →+ (I → E)) (mark : ∀ i, K i → E)
      (aff : E →+ Point ((markedShort g₂ g₃).baseChange F))
      (vec : ZMod N → Z → (Bool → Fin 2 → E) → Idx → F)
      (tor : ZMod N → Z → (Bool → Fin 2 → E) → ∀ i, Labels K i → F)
      (hn : ∀ i j, (2:ℕ) • aff (marks mark i j) ≠ 0)
      (hu : ∀ i j, markedX (aff (marks mark i j)) = algebraMap L F (u i j))
      (ht : ∀ i j, markedY (aff (marks mark i j)) = algebraMap L F (t i j))
      (inj : Function.Injective aff) (τ : F →+* ℂ)
      (compat : ∀ t i, base (basis.symm t).val i = (β.symm (t.1 i)).val)
      (emb : E →+ T) (hemb : Function.Injective emb)
      (hx : ∀ b z, b ≠ 0 → projC z = emb b → S z ≠ 0 → τ (markedX (aff b)) = U z / S z ^ 2)
      {δ : ℝ}, δ ≤ 1 →
      Fintype.card (Option (Bool × (Σ j, Labels K j)))*Fintype.card Idx ≤ N →
    let coords := gridPhysicalFamily (markedShort g₂ g₃) base mark aff ZMod.val N vec tor
    (∀ y : Fin d → ZMod N,
      let row := hpOrbitInput Q basis β idx (Multiplicative.ofAdd y)
      let P := combined (base row.2.1) row.2.2
      let a := coords row.1 row.2.1 row.2.2
      Good P (marks mark) →
      (∀ i, archAway projC emb (ρ/N) (P i) ∧ ∀ j,
        archAway projC emb (ρ/N) (P i + marks mark i j) ∧ archAway projC emb (ρ/N) (P i - marks mark i j)) →
      (∀ i, ‖τ (vec row.1 row.2.1 row.2.2 i)‖ ≤ H*N) ∧
      (∀ i j, ‖τ (a.Y i j)‖ ≤ H*N ∧ ‖τ ((a.Y i j)⁻¹)‖ ≤ H*N)) →
    ∃ bad : Finset (Fin d → ZMod N), (∀ x, (Finset.univ.filter fun a : Idx → ZMod N × ZMod N =>
      x + orbitShiftRow idx a ∈ bad).card * ⌊(N:ℝ)^δ⌋₊ ≤ Fintype.card (Idx → ZMod N × ZMod N)) ∧
    ∀ y ∉ bad, ∀ i, ‖τ (ratio (orbitProjectiveGrid Q basis β idx 1 (projection base mark coords)
      (Multiplicative.ofAdd y)) i)‖ ≤ exp (4*(D + log (D*(N:ℝ)^2))) := by
  have onto : Function.Surjective projC := fun t => ⟨(cover t).choose,(cover t).choose_spec.2⟩
  obtain ⟨ρ,hρ,hρ',grid⟩ := markedArchGrid projC Λ onto hinj exactness ω₁ ω₂ period_eq span
  obtain ⟨A,hA,xbd⟩ := markedArchCurveX projC M hM cover S U h hU hz
  obtain ⟨C,hC,combine⟩ := markedArchRatioCombine g₂ g₃ u t
  refine ⟨ρ,hρ,hρ',?_⟩
  intro H hH
  let D := max H (max C (A/ρ^2))
  have hd : H ≤ D := le_max_left _ _
  have dc : C ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have da : A/ρ^2 ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hD := hH.trans hd
  refine ⟨D,hD,?_⟩
  intro F _ _ _ N d _ idx Z E _ _ Q basis β base mark aff vec tor hn hu ht inj τ compat emb hemb hx δ hδ hN coords hb
  obtain ⟨bad,count,safe⟩ := grid idx Q basis β base compat emb hemb mark hδ hN
  refine ⟨bad,count,?_⟩
  intro y hy i
  obtain ⟨good,away⟩ := safe y hy
  obtain ⟨hv,hs⟩ := hb y good away
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have np : (0:ℝ) < N := zero_lt_one.trans_le n1
  let r := log (D*(N:ℝ)^2)
  have dn : 1 ≤ D*(N:ℝ)^2 := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ n1)
  have hr : 0 ≤ r := Real.log_nonneg dn
  have er : exp r = D*(N:ℝ)^2 := Real.exp_log (zero_lt_one.trans_le dn)
  have bound : H*N ≤ exp r := by
    rw [er]
    exact mul_le_mul hd (by nlinarith) np.le (zero_le_one.trans hD)
  have xbound (b : E) (haway : archAway projC emb (ρ/N) b) : ‖τ (markedX (aff b))‖ ≤ exp r := by
    refine (xbd emb (fun b => τ (markedX (aff b))) hx (div_pos hρ np) b haway).trans ?_
    rw [er,div_pow,div_div_eq_mul_div,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right da (sq_nonneg _)
  refine (combine F r hr idx Q basis β base mark aff vec tor hn hu ht inj τ y projC emb xbound good away
    (fun j => (hv j).trans bound) (fun j k => ⟨(hs j k).1.trans bound,(hs j k).2.trans bound⟩) i).trans ?_
  apply Real.exp_le_exp.mpr
  change max (4*(C+r)) (max r r) ≤ 4*(D+r)
  rw [max_self]
  exact max_le (by linarith) (by linarith)
#print axioms markedArchFixed
end Q484.HeightFull



