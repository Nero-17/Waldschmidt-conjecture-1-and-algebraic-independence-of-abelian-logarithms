import Q484.HeightFull.OrbitShiftPureBudget
import Q484.HeightFull.OrbitShiftLambdaSum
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
open MarkedProjection
variable {K : Type} [NormedField K] [DecidableEq K]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic] (emb : B →+ W.Point)
  {M : I → Type} [∀ i, Fintype (M i)] (D : ∀ i, M i → B)

def orbitShiftPureGood (z : Rows) : Prop :=
    let R := orbitShiftActual e Q basis β p t z
    let f := fun x : B => Real.log (max 1 ‖affineCoords W (emb x) false‖) / 2
    Good (fun i => R (.inl i)) D ∧ (∀ s i, R (.inr (s,i)) ≠ 0 ∧ emb (R (.inr (s,i))) ≠ 0) ∧
    ((∑ j, f (R j)) +
      (∑ i, ∑ k, (f (R (.inl i) - D i k) + f (R (.inl i) + D i k))) ≤
      ((Fintype.card J : ℝ) + 2 * ∑ i, (Fintype.card (M i) : ℝ)) * Real.log ‖(N : K)‖⁻¹) ∧
    ∀ {S : Type} [Fintype S] (u : S → Kˣ) (loss : S → ℝ) (m : S → ℕ)
      (_ : ∀ i, Real.log (max 1 (max ‖(u i : K)‖ ‖(↑(u i)⁻¹ : K)‖)) ≤
        loss i + m i * MarkedUnit.rowLambda (fun j : Bool × Fin 2 =>
          affineCoords W (emb (R (.inr j))) false))
      (a : S → ℕ) (sign : S → Bool),
      ‖∏ i, (if sign i then (u i : K) else (↑(u i)⁻¹ : K)) ^ a i‖ ≤
        (2 : ℝ) ^ ((∑ i, (a i : ℝ) * (loss i + m i * (4 * Real.log ‖(N : K)‖⁻¹))) /
          Real.log 2)

theorem orbitShiftPureSelected (sample : Finset Rows) (x : Rows) (c : ℕ)
    (bound : (sample.filter fun y => x+y ∈ orbitShiftLocalBad e Q basis β p t W emb
      (orbitDeleted D)).card ≤ c) :
    (sample.filter fun y => ¬ orbitShiftPureGood e Q basis β p t W emb D (x+y)).card ≤ c := by
  refine le_trans (card_le_card ?_) bound
  intro y hy
  obtain ⟨h,hn⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨h,?_⟩
  by_contra hz
  apply hn
  have hs := orbitShiftLambdaSum e Q basis β p t W emb D (x+y) hz
  refine ⟨hs.1,fun s i => ⟨hs.2.1 s i,?_⟩,hs.2.2,?_⟩
  · exact (orbitShiftPureLambda e Q basis β p t W emb D (x+y) hz s i).2.1
  · intro S inst u loss m hu a sign
    exact orbitShiftPureBudget e Q basis β p t W emb D (x+y) hz u loss m hu a sign
#print axioms orbitShiftPureSelected
end
end Q484.Height
