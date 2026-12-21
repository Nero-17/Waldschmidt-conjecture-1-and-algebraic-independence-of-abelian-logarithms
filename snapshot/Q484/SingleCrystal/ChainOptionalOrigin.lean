import Q484.CrystalFull.JetMarkedOrbitTorAway
import Q484.SingleCrystal.ChainLiftOrbitReceive
namespace Q484.HeightFull
open NumberField Q484.Local Q484.AddChange Q484.Height.MarkedProjection
open scoped Classical
open Q484.Crystal Q484.Height Q484.Height.MarkedUnit Q484.HeightGrid
set_option maxHeartbeats 3000000
variable {L I : Type} [Field L] [NumberField L] [Fintype I] [LinearOrder I]
    {K : I → Type} [∀ i, Fintype (K i)]
    [Algebra L ℂ] {C : Type} [AddCommGroup C]

theorem jetMarkedOrbitTorAwayOptional {g₂ g₃ : L}
    (extn : SigmaExtension (markedShort g₂ g₃).Point L)
    (q : ∀ i, K i → (markedShort g₂ g₃).Point) (origin : Nonempty I → ∃ pt : (markedShort g₂ g₃).Point, addOrderOf pt = 0)
    (hq : ∀ i k, q i k ≠ 0) (hr : ∀ i k, markedY (q i k) ≠ 0) (H₀ : Type) [AddCommGroup H₀] (φ₀ : H₀ →+ (markedShort g₂ g₃).Point)
    (T₀ : ∀ i, K i → Type) [∀ i k, AddCommGroup (T₀ i k)]
    (pr₀ : ∀ i k, T₀ i k →+ H₀) (κ₀ : ∀ i k, (pr₀ i k).ker ≃+ Additive Lˣ)
    (s₀ : ∀ i k, H₀ → T₀ i k) (hs₀ : ∀ i k a, pr₀ i k (s₀ i k a) = a)
    (x₀ : ∀ i k, T₀ i k)
    {S aux X Y ζ : ℂ → ℂ} (disc : SlopeDisc S aux X Y ζ ⊤)
    (emb : (markedShort g₂ g₃).Point →+ C) (proj : ℂ →+ C)
    {Λ quasi : ℤ × ℤ →+ ℂ} (periods : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z)
    (log : (markedShort g₂ g₃).Point → ℂ) (law : ∀ a, proj (log a) = emb a)
    (realize : ∀ a b c, algebraMap L ℂ ((extn.μ a b c).toMul : L) =
      sigmaMultiply S (log a) (log b) (log c))
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap L ℂ g₂ / 2) :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F] [Algebra F ℂ],
      let σ := algebraMap L F
      let j := markedMapPoint σ g₂ g₃
      let B := (markedShort (σ g₂) (σ g₃)).Point
      ∀ (D : SigmaExtension B F) (emb' : B →+ C) (log' : B → ℂ),
      (∀ z, algebraMap F ℂ (σ z) = algebraMap L ℂ z) →
      (∀ a, emb' (j a) = emb a) → (∀ a, proj (log' a) = emb' a) →
      (∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
        sigmaMultiply S (log' a) (log' b) (log' c)) →
      (∀ a z, proj z = emb' a → a ≠ 0 → S z ≠ 0) →
      (∀ a z, proj z = emb' a → a ≠ 0 → algebraMap F ℂ (markedX a) = X z) →
      (∀ a z, proj z = emb' a → a ≠ 0 → algebraMap F ℂ (markedY a) = Y z) →
    ∃ cost : FinitePlace F → ℝ, (∀ v, 0 ≤ cost v) ∧ (∀ s, coefficientCost s cost (fun _ => 0) ≤ D₀) ∧
    ∀ (N d : ℕ) [NeZero N] (idx : Fin d ≃ Col I (PairIndex I))
    (Z : Type) [AddCommGroup Z] (Q : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (H : Type) [AddCommGroup H] (β : killedBy N H ≃+ ZMod N × ZMod N)
    (b : Z → I → H) (aff : H →+ ((markedShort g₂ g₃).baseChange F).Point)
    (mark : ∀ i, K i → H),
    ∀ (φ : H →+ B), Function.Injective φ →
    ∀ (T : ∀ i, K i → Type) [∀ i k, AddCommGroup (T i k)]
        (pr : ∀ i k, T i k →+ H) (κ : ∀ i k, (pr i k).ker ≃+ Additive Fˣ)
        (sec : ∀ i k, H → T i k) (hsec : ∀ i k a, pr i k (sec i k a) = a)
        (lift : ∀ i k, Z →+ T i k),
      (∀ i k z, pr i k (lift i k z) = b z i) →
      (∀ i k a b, κ i k ⟨sec i k a + sec i k b - sec i k (a+b), by
        change pr i k _ = 0
        rw [map_sub,map_add,hsec,hsec,hsec,sub_self]⟩ = D.μ (φ a) (φ b) (φ (mark i k))) →
      (∀ i k, φ (mark i k) = j (q i k)) →
      ∀ (incl : H₀ →+ H) (inclT : ∀ i k, T₀ i k →+ T i k),
      (∀ a, φ (incl a) = j (φ₀ a)) →
      (∀ i k, inclT i k (x₀ i k) = lift i k (N • Q)) →
      (∀ i k a, incl (pr₀ i k a) = pr i k (inclT i k a)) →
      (∀ i k u, inclT i k ((κ₀ i k).symm (Additive.ofMul u)).val =
        ((κ i k).symm (Additive.ofMul (Units.map σ.toMonoidHom u))).val) →
      (∀ i k, inclT i k (s₀ i k (pr₀ i k (x₀ i k))) = sec i k (incl (pr₀ i k (x₀ i k)))) →
    let tor := hpMarkedTor pr κ sec hsec (fun i k => lift i k)
    ∀ (cover : ∀ a, j a ∈ Set.range φ)
      (coord : ∀ a, markedX (φ a) = markedX (aff a)),
    ∃ aux : ∀ i, K i → Fin 3 → H,
    ∀ (v : FinitePlace F) (M : ℕ), 0 < M → ∀ y : Fin d → ZMod N,
    let row := hpOrbitInput Q basis β idx (Multiplicative.ofAdd y)
    let z := tor row.1 row.2.1 row.2.2
    Good (b row.2.1) mark →
    (∀ i k, ∀ w ∈ slopeWindow (mark i k) (aux i k), b row.2.1 i+w ≠ 0 →
      v (markedX (aff (b row.2.1 i+w))) ≤ Real.exp (2*Real.log ((v ((M*N:ℕ):F))⁻¹))) →
    ∀ i k, Real.log (max 1 (max (v (z i k)) (v ((z i k)⁻¹)))) ≤
      66*cost v+14*Real.log ((v ((M*N:ℕ):F))⁻¹) := by
  by_cases hi : Nonempty I
  · obtain ⟨pt,hpt⟩ := origin hi
    exact jetMarkedOrbitTorAway extn q pt hpt hq hr H₀ φ₀ T₀ pr₀ κ₀ s₀ hs₀ x₀
      disc emb proj periods exactness log law realize simple ode
  refine ⟨0,le_rfl,?_⟩
  intro F _ _ _ _ σ j B D emb' log' comp comm law' realize' nz hp hy
  refine ⟨fun _ => 0,fun _ => le_rfl,?_,?_⟩
  · intro s
    simp [coefficientCost]
  intro N d _ idx Z _ Q basis H _ β b aff mark φ hinj T instT pr κ sec hsec lift hl hμ heq incl inclT ec tx tp tk ts tor cover coord
  refine ⟨fun i => (hi ⟨i⟩).elim,?_⟩
  intro v M hM y row z good last i
  cases i with
  | inl i => exact (hi ⟨i⟩).elim
  | inr j => intro k; exact isEmptyElim (show Empty from k)

#print axioms jetMarkedOrbitTorAwayOptional
end Q484.HeightFull

namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedUnit Q484.HeightGrid Q484.Local Q484.AddChange
open scoped Classical
set_option maxHeartbeats 2400000
variable {K C : Type} [Field K] [NumberField K] [Algebra K ℂ] [AddCommGroup C]
    {g₂ g₃ : K}

open Q484.Height.MarkedProjection
open Q484.Crystal
theorem chainLiftOrbitReceiveOptional {I : Type} [LinearOrder I] [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    (E : SigmaExtension (markedShort g₂ g₃).Point K)
    (q : ∀ i, J i → (markedShort g₂ g₃).Point) (origin : Nonempty I → ∃ pt : (markedShort g₂ g₃).Point, addOrderOf pt = 0)
    (hq : ∀ i k, q i k ≠ 0) (hr : ∀ i k, markedY (q i k) ≠ 0) (H₀ : Type) [AddCommGroup H₀] (φ₀ : H₀ →+ (markedShort g₂ g₃).Point)
    (T₀ : ∀ i, J i → Type) [∀ i k, AddCommGroup (T₀ i k)]
    (pr₀ : ∀ i k, T₀ i k →+ H₀) (κ₀ : ∀ i k, (pr₀ i k).ker ≃+ Additive Kˣ)
    (s₀ : ∀ i k, H₀ → T₀ i k) (hs₀ : ∀ i k a, pr₀ i k (s₀ i k a) = a)
    (x₀ : ∀ i k, T₀ i k)
    {S A X Y ζ : ℂ → ℂ} (disc : SlopeDisc S A X Y ζ ⊤)
    (ι : (markedShort g₂ g₃).Point →+ C) (proj : ℂ →+ C)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z)
    (log : (markedShort g₂ g₃).Point → ℂ) (law : ∀ a, proj (log a) = ι a)
    (realize : ∀ a b c, algebraMap K ℂ ((E.μ a b c).toMul : K) =
      sigmaMultiply S (log a) (log b) (log c))
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap K ℂ g₂ / 2)     (M : Type) [NormedField M] [CharZero M] [IsUltrametricDist M] :
    ∃ (win : ∀ i, J i → Fin 3 → (markedShort g₂ g₃).Point) (D₀ : ℝ), 0 ≤ D₀ ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [Algebra F ℂ],
      let σ := algebraMap K F
      let j := markedMapPoint σ g₂ g₃
      let B := (markedShort (σ g₂) (σ g₃)).Point
      ∀ (D : SigmaExtension B F) (ι' : B →+ C) (log' : B → ℂ),
      (∀ z, algebraMap F ℂ (σ z) = algebraMap K ℂ z) →
      (∀ a, ι' (j a) = ι a) → (∀ a, proj (log' a) = ι' a) →
      (∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
        sigmaMultiply S (log' a) (log' b) (log' c)) →
      (∀ a z, proj z = ι' a → a ≠ 0 → S z ≠ 0) →
      (∀ a z, proj z = ι' a → a ≠ 0 → algebraMap F ℂ (markedX a) = X z) →
      (∀ a z, proj z = ι' a → a ≠ 0 → algebraMap F ℂ (markedY a) = Y z) →
      ∀ (τ : F →+* M) (b : ℝ), 1 ≤ b →
      ∀ (U H : Type) [AddCommGroup U] [AddCommGroup H] (φ : H →+ B),
      Function.Injective φ →
      ∀ (r : ∀ i, J i → H) (T : ∀ i, J i → Type) [∀ i k, AddCommGroup (T i k)]
        (pr : ∀ i k, T i k →+ H) (κ : ∀ i k, (pr i k).ker ≃+ Additive Fˣ)
        (s : ∀ i k, H → T i k) (hs : ∀ i k a, pr i k (s i k a) = a)
        (lift : ∀ i k, U →+ T i k)
        (basePt : U → I → H),
      (∀ i k z, pr i k (lift i k z) = basePt z i) →
      (∀ i k a b, κ i k ⟨s i k a + s i k b - s i k (a+b), by
        change pr i k _ = 0
        rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) (φ (r i k))) →
      (∀ i k, φ (r i k) = j (q i k)) →
      ∀ (p x : U) (N n : ℕ) [NeZero N] (basis : killedBy N U ≃+ TorsionCoords I N)
        (β : killedBy N H ≃+ ZMod N × ZMod N) (f : Col I (PairIndex I) ≃ Fin n),
      N • x = p →
      ∀ (e : H₀ →+ H) (t : ∀ i k, T₀ i k →+ T i k),
      (∀ a, φ (e a) = j (φ₀ a)) →
      (∀ i k, t i k (x₀ i k) = lift i k p) →
      (∀ i k a, e (pr₀ i k a) = pr i k (t i k a)) →
      (∀ i k u, t i k ((κ₀ i k).symm (Additive.ofMul u)).val =
        ((κ i k).symm (Additive.ofMul (Units.map σ.toMonoidHom u))).val) →
      (∀ i k, t i k (s₀ i k (pr₀ i k (x₀ i k))) = s i k (e (pr₀ i k (x₀ i k)))) →
      ∀ y : Multiplicative (Fin n → ZMod N),
      let row := hpOrbitInput x basis β f.symm y
      let tor := hpMarkedTor pr κ s hs (fun i k => lift i k) row.1 row.2.1 row.2.2
      Good (basePt row.2.1) r → ∀ i k,
      (∀ w ∈ slopeWindow (j (q i k)) (j ∘ win i k),
        φ (basePt row.2.1 i)+w ≠ 0 → ‖τ (markedX (φ (basePt row.2.1 i)+w))‖ ≤ b^12) →
      ‖τ (tor (.inl i) k)‖ ≤ Real.exp (66*D₀)*b^84 ∧
        ‖(τ (tor (.inl i) k))⁻¹‖ ≤ Real.exp (66*D₀)*b^84 := by
  by_cases hi : Nonempty I
  · obtain ⟨pt,hpt⟩ := origin hi
    exact chainLiftOrbitReceive E q pt hpt hq hr H₀ φ₀ T₀ pr₀ κ₀ s₀ hs₀ x₀
      disc ι proj h exactness log law realize simple ode M
  refine ⟨fun i => (hi ⟨i⟩).elim,0,le_rfl,?_⟩
  intros
  exact (hi ⟨by assumption⟩).elim

#print axioms chainLiftOrbitReceiveOptional
end Q484.HeightFull
