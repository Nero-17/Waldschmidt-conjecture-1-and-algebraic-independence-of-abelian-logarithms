import Q484.HeightFull.MarkedArchFixed
import Q484.HeightFull.MarkedArchVecFamily
import Q484.HeightFull.MarkedArchTorRows
import Q484.HeightFull.MarkedArchTorPeriod
import Q484.HeightFull.MarkedArchPeriods
open Filter Topology
namespace Q484.HeightFull
open Q484.Height Q484.Crystal Q484.Height.MarkedProjection Real WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
variable {L I T : Type} [Field L] [NumberField L] [AddCommGroup T] {K : I → Type}
  [LinearOrder I] [Fintype I] [∀ i, Fintype (Labels K i)]
local notation "Idx" => (I ⊕ (Bool × Fin 2))
open NumberField Q484.Local Q484.Height.MarkedUnit

theorem markedArchLocal (g₂ g₃ : L) (u t : ∀ i, Labels K i → L)

    (projC : ℂ →+ T) (Λ quasi : ℤ × ℤ →+ ℂ) (P : FW.Periods)
    (eq : ∀ k, Λ k = FW.period P k) (onto : Function.Surjective projC)
    (exactness : ∀ w, projC w = 0 ↔ ∃ a, Λ a = w)
    (S U : ℂ → ℂ) (h : SigmaPeriods S Λ quasi) (hU : Continuous U)
    (hz : ∀ z, S z = 0 → projC z = 0)
    (w z₀ c s : ∀ i, Labels K i → ℂ) (hw' : ∀ i j, S (w i j) ≠ 0)
    {G : Type} [AddCommGroup G] (expV : ℂ × ℂ →+ G) (sec : T → G) (inc : ℂ →+ G)
    (ζ : ℂ → ℂ) (ch : ∀ a b, projC a ≠ 0 → expV (a,b + ζ a) = sec (projC a) + inc b)
    (vertical : ∀ a, expV (0,a) = 0 → a = 0)
    (periodV : ∀ k, expV (Λ k,quasi k) = 0)
    (proj : ∀ a b, expV (a,b) = 0 → projC a = 0)
    (Z₀ T₀ : Idx → ℂ) (reg : ∀ p, projC p ≠ 0 → ContinuousAt ζ p)
    (pole : ∀ p, projC p = 0 → ∃ g : ℂ → ℂ, ContinuousAt g p ∧
      ∀ᶠ z in 𝓝 p, z ≠ p → (z-p)*ζ z = g z) :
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
    ∀ {A : Type} [AddCommGroup A] (extn : SigmaExtension A F) (ι : A →+ T) (lg : A → ℂ)
      (_law : ∀ a, projC (lg a) = ι a)
      (_realize : ∀ a b d, τ ((extn.μ a b d).toMul : F) = sigmaMultiply S (lg a) (lg b) (lg d))
      (b : ∀ i, Labels K i → A) (f : ∀ i j, Z →+ extn.Point (b i j))
      (a : ∀ i, Labels K i → F),
      (∀ i j, ι (b i j) = projC (w i j)) →
      (∀ i j, ι (f i j (N • Q)).base = projC (z₀ i j)) →
      (∀ i j, τ ((f i j (N • Q)).value.toMul : F) = c i j) →
      (∀ i j, τ (a i j) = s i j) →
      (∀ (i : I) (j : K i) v, ι (f (.inl i) j v).base = emb (base v i)) →
      (∀ i j, emb (marks mark i j) = projC (w i j)) →
      (∀ y : Fin d → ZMod N,
        let row := hpOrbitInput Q basis β idx (Multiplicative.ofAdd y)
        let pts := combined (base row.2.1) row.2.2
        Good pts (marks mark) →
        (∀ i j, (coords row.1 row.2.1 row.2.2).Y i j = a i j * ((f i j row.2.1).value.toMul : F)) ∧
        ∀ i, ∃ r : ℕ, r ≤ N ∧ N • (sec (emb (pts i)) + inc (τ (vec row.1 row.2.1 row.2.2 i))) =
          r • expV (Z₀ i,T₀ i)) →
    ∃ bad : Finset (Fin d → ZMod N), (∀ x, (Finset.univ.filter fun a : Idx → ZMod N × ZMod N =>
      x + orbitShiftRow idx a ∈ bad).card * ⌊(N:ℝ)^δ⌋₊ ≤ Fintype.card (Idx → ZMod N × ZMod N)) ∧
    ∀ y ∉ bad, ∀ i, ‖τ (ratio (orbitProjectiveGrid Q basis β idx 1 (projection base mark coords)
      (Multiplicative.ofAdd y)) i)‖ ≤ exp (4*(D + log (D*(N:ℝ)^2))) := by
  obtain ⟨hinj,span,M,hM,cover⟩ := markedArchPeriods P Λ eq projC onto exactness
  obtain ⟨ρ,hρ,hρ',fixed⟩ := markedArchFixed g₂ g₃ u t projC Λ quasi hinj exactness P.a P.b
    eq span M hM cover S U h hU hz
  obtain ⟨g,hg⟩ := SigmaExtension.markedArchTorPeriod P Λ quasi eq
  obtain ⟨B,hB,tb⟩ := markedArchTorRows projC M hM cover S h hz exactness g hg w z₀ c s hw' ρ hρ hρ'
  obtain ⟨C,hC,vb⟩ := markedArchVecFamily expV projC sec inc ζ ch P Λ quasi eq exactness vertical
    periodV proj onto Z₀ T₀ reg pole hρ hρ'
  obtain ⟨D,hD,bound⟩ := fixed (max B C) (hB.trans (le_max_left _ _))
  refine ⟨D,hD,?_⟩
  intro F _ _ _ N d _ idx Z E _ _ Q basis β base mark aff vec tor hn hu ht inj τ compat emb hemb hx δ hδ hN
    coords A _ extn ι lg law realize b f a hw h₀ hc hs hb hm identity
  letI : Algebra F ℂ := τ.toAlgebra
  let Y := fun y : Fin d → ZMod N =>
    let row := hpOrbitInput Q basis β idx (Multiplicative.ofAdd y)
    (coords row.1 row.2.1 row.2.2).Y
  have torus := tb F idx Q basis β base mark emb extn ι lg law realize b f a Y hw h₀ hc hs hb hm
    (fun y good => (identity y good).1)
  apply bound F idx Q basis β base mark aff vec tor hn hu ht inj τ compat emb hemb hx hδ hN
  intro y row pts vals good away
  constructor
  · intro i
    obtain ⟨r,hr,he⟩ := (identity y good).2 i
    exact (vb emb i N r (NeZero.pos N) hr _ (away i).1 _ he).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  · intro i j
    have hle := mul_le_mul_of_nonneg_right (le_max_left B C) (Nat.cast_nonneg (α:=ℝ) N)
    exact ⟨(torus y good away i j).1.trans hle,(torus y good away i j).2.trans hle⟩
#print axioms markedArchLocal
end Q484.HeightFull

