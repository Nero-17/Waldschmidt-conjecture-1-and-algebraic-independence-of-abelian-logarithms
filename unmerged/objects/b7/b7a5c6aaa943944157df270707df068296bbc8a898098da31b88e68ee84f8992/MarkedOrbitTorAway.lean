import Q484.HeightFull.MarkedLiftOrbitAway
import Q484.HeightFull.MarkedAwayWindow
import Q484.HeightFull.MarkedFiniteRadius
namespace Q484.HeightFull
open NumberField Q484.Local Q484.AddChange Q484.Height.MarkedProjection
open scoped Classical
open Q484.Crystal Q484.Height Q484.Height.MarkedUnit Q484.HeightGrid
set_option maxHeartbeats 3000000
variable {L I : Type} [Field L] [NumberField L] [Fintype I] [LinearOrder I]
    {K : I → Type} [∀ i, Fintype (K i)]
    [Algebra L ℂ] {C : Type} [AddCommGroup C]

theorem markedOrbitTorAway {g₂ g₃ : L}
    (extn : SigmaExtension (markedShort g₂ g₃).Point L)
    (q : ∀ i, K i → (markedShort g₂ g₃).Point) (originPt : (markedShort g₂ g₃).Point) (hA : addOrderOf originPt = 0)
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
    Good (combined (b row.2.1) row.2.2) (marks mark) →
    (∀ i k, ∀ w ∈ slopeWindow (mark i k) (aux i k), b row.2.1 i+w ≠ 0 →
      v (markedX (aff (b row.2.1 i+w))) ≤ Real.exp (2*Real.log ((v ((M*N:ℕ):F))⁻¹))) →
    ∀ i k, Real.log (max 1 (max (v (z i k)) (v ((z i k)⁻¹)))) ≤
      66*cost v+14*Real.log ((v ((M*N:ℕ):F))⁻¹) := by
  obtain ⟨win,D₀,nn,works⟩ := markedLiftOrbitAway extn q originPt hA hq hr H₀ φ₀ T₀ pr₀ κ₀ s₀ hs₀ x₀
    disc emb proj periods exactness log law realize simple ode
  refine ⟨D₀,nn,?_⟩
  intro F _ _ _ _ σ j B D emb' log' comp comm law' realize' nz hp hy
  obtain ⟨cost,hc,hcost,bound⟩ := works F D emb' log' comp comm law' realize' nz hp hy
  refine ⟨cost,hc,hcost,?_⟩
  intro N d _ idx Z _ Q basis H _ β b aff mark φ hinj T instT pr κ sec hsec lift hl hμ heq incl inclT ec tx tp tk ts tor cover coord
  letI := instT
  obtain ⟨aux,_,transfer⟩ := markedAwayWindow j φ cover aff coord q mark heq win
  refine ⟨aux,?_⟩
  intro v M hM y row z good last
  apply bound v Z H φ hinj mark T pr κ sec hsec lift b hl hμ heq (N • Q) Q N d basis β idx.symm rfl
    incl inclT ec tx tp tk ts (Multiplicative.ofAdd y) good M hM
  apply transfer v _ (b row.2.1)
  intro i k w hw hn
  exact (last i k w hw hn).trans_eq ((markedFiniteRadius F M N hM (NeZero.pos N)).2.2 v)

#print axioms markedOrbitTorAway
end Q484.HeightFull
