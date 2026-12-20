import Q484.HeightFull.OrbitShiftDeepAll
import Q484.HeightFull.OrbitShiftLocal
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


theorem orbitShiftLocalAll {L W P : Type} [Fintype P]
    (row : ∀ z, (basis z).1 = coordinateKilledBy N I b (torsionProjection N p z))
    (ht : Function.Injective t) (recv : Finset L) (arch : W → Finset Rows)
    (c : ℕ) {δ : ℝ} (hd : δ ≤ 1)
    {K : L → Type} [∀ l, NormedField (K l)] [∀ l, IsUltrametricDist (K l)]
    [∀ l, CharZero (K l)] [∀ l, DecidableEq (K l)]
    (curve : ∀ l, WeierstrassCurve.Affine (K l)) [∀ l, (curve l).IsElliptic]
    (h₁ : ∀ l, (curve l).a₁ = 0) (h₂ : ∀ l, (curve l).a₂ = 0) (h₃ : ∀ l, (curve l).a₃ = 0)
    (ha : ∀ l, ‖(curve l).a₄‖ ≤ 1) (hb : ∀ l, ‖(curve l).a₆‖ ≤ 1)
    (emb : ∀ l, B →+ (curve l).Point) (inj : ∀ l, Function.Injective (emb l))
    {T : I → Type} [∀ i, Fintype (T i)] (pts : ∀ i, T i → B)
    (hr : Fintype.card J + 2 * (∑ i, Fintype.card (T i)) ≤ N)
    (hg : Fintype.card J + 2 * (∑ i, Fintype.card (T i)) ≤ c)
    (shift : W → Rows → J → ℂ) (pole : W → J → P → ℂ) (ω₁ ω₂ : W → ℂ)
    (u v : W → ℂ →L[ℝ] ℝ) (hu : ∀ w, u w (ω₁ w) = 1) (hu' : ∀ w, u w (ω₂ w) = 0)
    (hv : ∀ w, v w (ω₁ w) = 0) (hv' : ∀ w, v w (ω₂ w) = 1)
    (C ε : W → ℝ) (hC : ∀ w, 0 ≤ C w) (hε : ∀ w, 0 ≤ ε w)
    (cu : ∀ w, ‖u w‖ ≤ C w) (cv : ∀ w, ‖v w‖ ≤ C w)
    (hsmall : ∀ w, 16*C w*ε w*N ≤ 1) (hP : Fintype.card P*Fintype.card J ≤ N)
    (perm : W → J → Equiv.Perm A)
    (harch : ∀ w x (a : J → A), x + orbitShiftRow e a ∈ arch w →
      ∃ j r, ∃ k l : ℤ, let z := perm w j (orbitShiftPair e j (x+orbitShiftRow e a));
        dist (shift w x j + ((z.1.val:ℝ)/N) • ω₁ w + ((z.2.val:ℝ)/N) • ω₂ w)
          (pole w j r + (k:ℝ) • ω₁ w + (l:ℝ) • ω₂ w) < 8*ε w) :
    let q := ⌊(N:ℝ)^δ⌋₊
    (∀ w x, (univ.filter fun a : J → A => x + orbitShiftRow e a ∈ arch w).card * q ≤
      Fintype.card (J → A)) ∧
    (∀ l ∈ recv, ∀ x, (univ.filter fun a : J → A => x + orbitShiftRow e a ∈ orbitShiftLocalBad e Q basis β p t (curve l) (emb l) (MarkedProjection.orbitDeleted pts)).card * q ≤
      Fintype.card (J → A)) ∧
    ∃ loci : L → Rows → J → Finset A,
      (∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ c) ∧
      (∀ l ∉ recv, ∀ x y, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
        x+y ∈ orbitShiftLocalBad e Q basis β p t (curve l) (emb l) (MarkedProjection.orbitDeleted pts) → ∃ j, orbitShiftPair e j (x+y) ∈ loci l x j) :=
  orbitShiftDeepAll e Q basis β b p t row ht recv (fun l => orbitShiftLocalBad e Q basis β p t (curve l) (emb l) (MarkedProjection.orbitDeleted pts)) arch c hd curve h₁ h₂ h₃ ha hb
    emb inj (fun _ => MarkedProjection.orbitDeleted pts) (fun _ _ => (MarkedProjection.orbitDeleted_card pts).trans hr)
    (fun _ _ => (MarkedProjection.orbitDeleted_card pts).trans hg)
    (fun l => orbitShiftLocalCover e Q basis β p t (curve l) (emb l) (MarkedProjection.orbitDeleted pts))
    shift pole ω₁ ω₂ u v hu hu' hv hv' C ε hC hε cu cv hsmall hP perm harch

end
#check Q484.Height.orbitShiftLocalAll
#print axioms Q484.Height.orbitShiftLocalAll
end Q484.Height
