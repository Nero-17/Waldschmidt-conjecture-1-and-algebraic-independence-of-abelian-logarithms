import Q484.HeightFull.MarkedArchLocal
import Q484.HeightFull.MarkedArchPlaces
open Filter Topology
namespace Q484.HeightFull
open Q484.Height Q484.Crystal Q484.Height.MarkedProjection Real WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 3800000
set_option maxRecDepth 8000
variable {L I : Type} [Field L] [NumberField L] {K : I → Type}
  [LinearOrder I] [Fintype I] [∀ i, Fintype (Labels K i)]
local notation "Idx" => (I ⊕ (Bool × Fin 2))
open NumberField Q484.Local Q484.Height.MarkedUnit Q484.Scales

structure MarkedArchModel (K : I → Type) (T G : Type) [AddCommGroup T] [AddCommGroup G] where
  projC : ℂ →+ T
  Λ : ℤ × ℤ →+ ℂ
  quasi : ℤ × ℤ →+ ℂ
  P : FW.Periods
  eq : ∀ k, Λ k = FW.period P k
  onto : Function.Surjective projC
  exactness : ∀ w, projC w = 0 ↔ ∃ a, Λ a = w
  S : ℂ → ℂ
  U : ℂ → ℂ
  h : SigmaPeriods S Λ quasi
  hU : Continuous U
  hz : ∀ z, S z = 0 → projC z = 0
  w : ∀ i, Labels K i → ℂ
  z₀ : ∀ i, Labels K i → ℂ
  c : ∀ i, Labels K i → ℂ
  s : ∀ i, Labels K i → ℂ
  hw : ∀ i j, S (w i j) ≠ 0
  expV : ℂ × ℂ →+ G
  sec : T → G
  inc : ℂ →+ G
  ζ : ℂ → ℂ
  ch : ∀ a b, projC a ≠ 0 → expV (a,b + ζ a) = sec (projC a) + inc b
  vertical : ∀ a, expV (0,a) = 0 → a = 0
  periodV : ∀ k, expV (Λ k,quasi k) = 0
  proj : ∀ a b, expV (a,b) = 0 → projC a = 0
  Z₀ : Idx → ℂ
  T₀ : Idx → ℂ
  reg : ∀ p, projC p ≠ 0 → ContinuousAt ζ p
  pole : ∀ p, projC p = 0 → ∃ g : ℂ → ℂ, ContinuousAt g p ∧
      ∀ᶠ z in 𝓝 p, z ≠ p → (z-p)*ζ z = g z

theorem markedArchOrbitScale (g₂ g₃ : L) (u t : ∀ i, Labels K i → L)
    {T G : (L →+* ℂ) → Type} [∀ σ, AddCommGroup (T σ)] [∀ σ, AddCommGroup (G σ)]
    (model : ∀ σ, MarkedArchModel K (T σ) (G σ)) :
    ∀ {m deg : ℕ → ℕ}, PaperScale m deg → ∀ a : ℕ, ∀ᶠ n in atTop, ∀ w : ℕ, 2 ≤ w →
    let N := m n ^ a
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ A₀ ≤ smoothR (m n)^w ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F] [NeZero N] {d : ℕ}
    (idx : Fin d ≃ Col I (PairIndex I))
      {Z E : Type} [AddCommGroup Z] [AddCommGroup E] (Q : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
      (β : killedBy N E ≃+ ZMod N × ZMod N)
      (base : Z →+ (I → E)) (mark : ∀ i, K i → E)
      (aff : E →+ Point ((markedShort g₂ g₃).baseChange F))
      (vec : ZMod N → Z → (Bool → Fin 2 → E) → Idx → F)
      (tor : ZMod N → Z → (Bool → Fin 2 → E) → ∀ i, Labels K i → F)
      (hn : ∀ i j, (2:ℕ) • aff (marks mark i j) ≠ 0)
      (hu : ∀ i j, markedX (aff (marks mark i j)) = algebraMap L F (u i j))
      (ht : ∀ i j, markedY (aff (marks mark i j)) = algebraMap L F (t i j))
      (inj : Function.Injective aff)
      (compat : ∀ t i, base (basis.symm t).val i = (β.symm (t.1 i)).val)
      {δ : ℝ}, δ ≤ 1 →
      Fintype.card (Option (Bool × (Σ j, Labels K j)))*Fintype.card Idx ≤ N →
    let coords := gridPhysicalFamily (markedShort g₂ g₃) base mark aff ZMod.val N vec tor
    ∀ {A : Type} [AddCommGroup A] (extn : SigmaExtension A F)
      (b : ∀ i, Labels K i → A) (f : ∀ i j, Z →+ extn.Point (b i j))
      (a : ∀ i, Labels K i → F),
      (∀ τ : F →+* ℂ,
        let σ := τ.comp (algebraMap L F)
        let R := model σ
        ∃ (emb : E →+ T σ) (ι : A →+ T σ) (lg : A → ℂ),
        Function.Injective emb ∧
        (∀ b z, b ≠ 0 → R.projC z = emb b → R.S z ≠ 0 → τ (markedX (aff b)) = R.U z / R.S z ^ 2) ∧
        (∀ a, R.projC (lg a) = ι a) ∧
        (∀ a b d, τ ((extn.μ a b d).toMul : F) = sigmaMultiply R.S (lg a) (lg b) (lg d)) ∧
        (∀ i j, ι (b i j) = R.projC (R.w i j)) ∧
        (∀ i j, ι (f i j (N • Q)).base = R.projC (R.z₀ i j)) ∧
        (∀ i j, τ ((f i j (N • Q)).value.toMul : F) = R.c i j) ∧
        (∀ i j, τ (a i j) = R.s i j) ∧
        (∀ (i : I) (j : K i) v, ι (f (.inl i) j v).base = emb (base v i)) ∧
        (∀ i j, emb (marks mark i j) = R.projC (R.w i j)) ∧
        (∀ y : Fin d → ZMod N,
          let row := hpOrbitInput Q basis β idx (Multiplicative.ofAdd y)
          let pts := combined (base row.2.1) row.2.2
          Good pts (marks mark) →
          (∀ i j, (coords row.1 row.2.1 row.2.2).Y i j = a i j * ((f i j row.2.1).value.toMul : F)) ∧
          ∀ i, ∃ r : ℕ, r ≤ N ∧ N • (R.sec (emb (pts i)) + R.inc (τ (vec row.1 row.2.1 row.2.2 i))) =
            r • R.expV (R.Z₀ i,R.T₀ i))) →
    ∃ bad : InfinitePlace F → Finset (Fin d → ZMod N),
      (∀ v x, (Finset.univ.filter fun l : Idx → ZMod N × ZMod N =>
        x + orbitShiftRow idx l ∈ bad v).card * ⌊(N:ℝ)^δ⌋₊ ≤ Fintype.card (Idx → ZMod N × ZMod N)) ∧
      ∀ v y, y ∉ bad v → ∀ i, ‖v.embedding (ratio (orbitProjectiveGrid Q basis β idx 1
        (projection base mark coords) (Multiplicative.ofAdd y)) i)‖ ≤ exp A₀ := by
  choose C hC localBound using fun σ =>
    let R := model σ
    markedArchLocal g₂ g₃ u t R.projC R.Λ R.quasi R.P R.eq R.onto R.exactness R.S R.U R.h R.hU
      R.hz R.w R.z₀ R.c R.s R.hw R.expV R.sec R.inc R.ζ R.ch R.vertical R.periodV R.proj R.Z₀ R.T₀ R.reg R.pole
  obtain ⟨D,hD,places⟩ := markedArchPlacesScale (I:=I) C hC
  intro m deg scale a
  filter_upwards [places scale a] with n row
  intro w hw N
  obtain ⟨A₀,hA,hsize,_,bound⟩ := row w hw
  refine ⟨A₀,hA,hsize,?_⟩
  intro F _ _ _ _ d idx Z E _ _ Q basis β base mark aff vec tor hn hu ht inj compat δ hδ hN coords
    A _ extn b f a₀ chart
  refine bound F d idx _ (fun y => ratio (orbitProjectiveGrid Q basis β idx 1
    (projection base mark coords) (Multiplicative.ofAdd y))) δ ?_
  intro τ
  obtain ⟨emb,ι,lg,hemb,hx,law,realize,hb,hz,hc,hs,hbase,hm,identity⟩ := chart τ
  exact localBound (τ.comp (algebraMap L F)) F idx Q basis β base mark aff vec tor hn hu ht inj
    τ compat emb hemb hx hδ hN extn ι lg law realize b f a₀ hb hz hc hs hbase hm identity
#print axioms markedArchOrbitScale
end Q484.HeightFull

