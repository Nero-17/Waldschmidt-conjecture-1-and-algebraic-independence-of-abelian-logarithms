import Q484.HeightFull.OrbitShiftAway
import Q484.HeightFull.OrbitRealizations
import Q484.HeightFull.ShortIntegralModels
namespace Q484.Height
open Q484.Crystal Q484.HeightFull NumberField MarkedUnit Finset
open scoped Classical
set_option maxHeartbeats 3000000
theorem orbitShortAway {K : Type} [Field K] [NumberField K] (g₂ g₃ : K) :
    ∃ M : ℕ, 0 < M ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      [he : (markedShort (algebraMap K F g₂) (algebraMap K F g₃)).IsElliptic]
      (B : Type) [AddCommGroup B]
      (aff : B →+ (markedShort (algebraMap K F g₂) (algebraMap K F g₃)).Point),
      Function.Injective aff →
    ∀ {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
      (e : Fin d ≃ Col I (PairIndex I)) {E : Type} [AddCommGroup E]
      (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
      (β : killedBy N B ≃+ ZMod N × ZMod N) (p : E →+ (I → B)),
      (∀ z, (basis z).1 = coordinateKilledBy N I β (torsionProjection N p z)) →
    ∀ {T : I → Type} [∀ i, Fintype (T i)]
      (q : ∀ i, T i → B) (aux : ∀ i, T i → Fin 3 → B)
      (recv : Finset (FinitePlace F)) (inside : FinitePlace F → Finset (Fin d → ZMod N)) (c : ℕ),
      Fintype.card (I ⊕ (Bool × Fin 2)) + 15 * (∑ i, Fintype.card (T i)) ≤ c →
    ∃ bad : FinitePlace F → Finset (Fin d → ZMod N), ∃ loci : FinitePlace F → (Fin d → ZMod N) → (I ⊕ (Bool × Fin 2)) → Finset (ZMod N × ZMod N),
      (∀ l ∈ recv, bad l = inside l) ∧
      (∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ c) ∧
      (∀ l ∉ recv, ∀ x y, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
        x+y ∈ bad l → ∃ j, orbitShiftPair e j (x+y) ∈ loci l x j) ∧
      ∀ l ∉ recv, ∀ z ∉ bad l,
      let R := Real.exp (2 * Real.log ((l ((M*N:ℕ):F))⁻¹))
      (∀ j, let P := orbitShiftActual e Q basis β p (AddMonoidHom.id B) z j
            P ≠ 0 ∧ l (markedX (aff P)) ≤ R) ∧
      ∀ i k, ∀ w ∈ slopeWindow (q i k) (aux i k),
        let P := p (orbitMarkedPoint Q basis (z ∘ e.symm)) i + w
        P ≠ 0 ∧ l (markedX (aff P)) ≤ R := by
  obtain ⟨M,hm,models⟩ := shortIntegralModels g₂ g₃
  refine ⟨M,hm,?_⟩
  intro F _ _ _ he B _ aff inj I _ _ N d _ e E _ Q basis β p row T _ q aux recv inside c hc
  obtain ⟨L,hL,hu,hz,σ,hσ⟩ := orbitRealizations F
  obtain ⟨W,hW,h₁,h₂,h₃,ha,hb,emb,hi,hx,hn⟩ := models F B aff inj L σ hσ
  exact orbitShiftAway e Q basis β β p (AddMonoidHom.id B) row q aux (fun _ _ h => h)
    recv inside M hm c hc (fun P => markedX (aff P)) W h₁ h₂ h₃ ha hb emb hi (fun v => hn v N) hx

#print axioms orbitShortAway
theorem orbitShortAwayBase {K : Type} [Field K] [NumberField K] (g₂ g₃ : K) :
    ∃ M : ℕ, 0 < M ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      [he : ((markedShort g₂ g₃).baseChange F).IsElliptic]
      (B : Type) [AddCommGroup B]
      (aff : B →+ WeierstrassCurve.Affine.Point ((markedShort g₂ g₃).baseChange F)),
      Function.Injective aff →
    ∀ {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
      (e : Fin d ≃ Col I (PairIndex I)) {E : Type} [AddCommGroup E]
      (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
      (β : killedBy N B ≃+ ZMod N × ZMod N) (p : E →+ (I → B)),
      (∀ z, (basis z).1 = coordinateKilledBy N I β (torsionProjection N p z)) →
    ∀ {T : I → Type} [∀ i, Fintype (T i)]
      (q : ∀ i, T i → B) (aux : ∀ i, T i → Fin 3 → B)
      (recv : Finset (FinitePlace F)) (inside : FinitePlace F → Finset (Fin d → ZMod N)) (c : ℕ),
      Fintype.card (I ⊕ (Bool × Fin 2)) + 15 * (∑ i, Fintype.card (T i)) ≤ c →
    ∃ bad : FinitePlace F → Finset (Fin d → ZMod N), ∃ loci : FinitePlace F → (Fin d → ZMod N) → (I ⊕ (Bool × Fin 2)) → Finset (ZMod N × ZMod N),
      (∀ l ∈ recv, bad l = inside l) ∧
      (∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ c) ∧
      (∀ l ∉ recv, ∀ x y, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
        x+y ∈ bad l → ∃ j, orbitShiftPair e j (x+y) ∈ loci l x j) ∧
      ∀ l ∉ recv, ∀ z ∉ bad l,
      let R := Real.exp (2 * Real.log ((l ((M*N:ℕ):F))⁻¹))
      (∀ j, let P := orbitShiftActual e Q basis β p (AddMonoidHom.id B) z j
            P ≠ 0 ∧ l (markedX (aff P)) ≤ R) ∧
      ∀ i k, ∀ w ∈ slopeWindow (q i k) (aux i k),
        let P := p (orbitMarkedPoint Q basis (z ∘ e.symm)) i + w
        P ≠ 0 ∧ l (markedX (aff P)) ≤ R := by
  obtain ⟨M,hm,h⟩ := orbitShortAway g₂ g₃
  refine ⟨M,hm,?_⟩
  intro F _ _ _
  have eq : (markedShort g₂ g₃).baseChange F =
      markedShort (algebraMap K F g₂) (algebraMap K F g₃) := by
    ext <;> simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  rw [eq]
  intro he
  exact h F
#print axioms orbitShortAwayBase
end Q484.Height
