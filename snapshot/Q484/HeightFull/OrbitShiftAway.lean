import Q484.HeightFull.OrbitShiftWindowNorm
import Q484.HeightFull.MarkedFiniteRadius
namespace Q484.Height
open Q484.Crystal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))
local notation "A" => (ZMod N × ZMod N)
variable {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
  (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
  (β : killedBy N U ≃+ ZMod N × ZMod N) (b : killedBy N B ≃+ ZMod N × ZMod N)
  (p : E →+ (I → B)) (t : U →+ B)
  (row : ∀ z, (basis z).1 = coordinateKilledBy N I b (torsionProjection N p z))

open Q484.HeightFull NumberField MarkedUnit
variable {F : Type} [Field F] [NumberField F] {T : I → Type} [∀ i, Fintype (T i)]
  (q : ∀ i, T i → B) (aux : ∀ i, T i → Fin 3 → B)

include row in
theorem orbitShiftAway (ht : Function.Injective t) (recv : Finset (FinitePlace F))
    (inside : FinitePlace F → Finset Rows) (M : ℕ) (hm : 0 < M)
    (c : ℕ) (hc : Fintype.card J + 15 * ∑ i, Fintype.card (T i) ≤ c)
    (X : B → F)
    {K : FinitePlace F → Type} [∀ l, NormedField (K l)] [∀ l, IsUltrametricDist (K l)]
    [∀ l, CharZero (K l)] [∀ l, DecidableEq (K l)]
    (curve : ∀ l, WeierstrassCurve.Affine (K l)) [∀ l, (curve l).IsElliptic]
    (h₁ : ∀ l, (curve l).a₁ = 0) (h₂ : ∀ l, (curve l).a₂ = 0) (h₃ : ∀ l, (curve l).a₃ = 0)
    (ha : ∀ l, ‖(curve l).a₄‖ ≤ 1) (hb : ∀ l, ‖(curve l).a₆‖ ≤ 1)
    (emb : ∀ l, B →+ (curve l).Point) (inj : ∀ l, Function.Injective (emb l))
    (hnorm : ∀ l, ‖(N:K l)‖ = l (N:F))
    (bound : ∀ l, ∀ P ≠ 0, l (X P) ≤ (l (M:F))⁻¹ ^ 2 * ‖affineCoords (curve l) (emb l P) false‖) :
    ∃ bad : FinitePlace F → Finset Rows, ∃ loci : FinitePlace F → Rows → J → Finset A,
      (∀ l ∈ recv, bad l = inside l) ∧
      (∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ c) ∧
      (∀ l ∉ recv, ∀ x y, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
        x+y ∈ bad l → ∃ j, orbitShiftPair e j (x+y) ∈ loci l x j) ∧
      ∀ l ∉ recv, ∀ z ∉ bad l,
      let R := Real.exp (2 * Real.log ((l ((M*N:ℕ):F))⁻¹))
      (∀ j, let P := orbitShiftActual e Q basis β p t z j
            P ≠ 0 ∧ l (X P) ≤ R) ∧
      ∀ i k, ∀ w ∈ slopeWindow (q i k) (aux i k),
        let P := p (orbitMarkedPoint Q basis (z ∘ e.symm)) i + w
        P ≠ 0 ∧ l (X P) ≤ R := by
  let bad := fun l => if l ∈ recv then inside l else
    orbitShiftLocalBad e Q basis β p t (curve l) (emb l) (hpSlopeWindow q aux)
  obtain ⟨loci,hl,ho⟩ := orbitShiftLocalLoci e Q basis β b p t row ht recv bad c curve h₁ h₂ h₃
    ha hb emb inj (hpSlopeWindow q aux) ((hpSlopeWindowCard q aux).trans hc) (fun l hl => if_neg hl)
  refine ⟨bad,loci,fun l hl => if_pos hl,hl,ho,?_⟩
  intro l hl z hz
  dsimp only [bad] at hz
  rw [if_neg hl] at hz
  intro R
  have he : R = (l (M:F))⁻¹^2 * (l (N:F))⁻¹^2 :=
    (markedFiniteRadius F M N hm (NeZero.pos N)).2.2 l
  rw [he]
  exact orbitShiftWindowNorm e Q basis β p t (curve l) (emb l) q aux z hz
    (fun P => l (X P)) _ _ (sq_nonneg _) (hnorm l) (bound l)

end
#print axioms orbitShiftAway
end Q484.Height
