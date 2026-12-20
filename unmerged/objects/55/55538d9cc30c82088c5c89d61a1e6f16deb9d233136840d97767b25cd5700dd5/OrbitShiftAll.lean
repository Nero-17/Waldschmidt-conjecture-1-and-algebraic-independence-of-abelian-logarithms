import Q484.HeightFull.OrbitShiftBallRate
import Q484.HeightFull.OrbitShiftArch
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

include row in
theorem orbitShiftAll {L W P : Type} [Fintype P]
    (ht : Function.Injective t) (recv : Finset L) (bad : L → Finset Rows) (arch : W → Finset Rows)
    (c : ℕ) {δ : ℝ} (hd : δ ≤ 1)
    (H : L → AddSubgroup B) (hN : ∀ l, ∀ z ∈ H l, N • z = 0 → z = 0)
    (D : L → J → Finset B) (hr : ∀ l ∈ recv, (∑ j, (D l j).card) ≤ N)
    (hg : ∀ l ∉ recv, (∑ j, (D l j).card) ≤ c)
    (cover : ∀ l, ∀ z ∈ bad l, ∃ j, ∃ r ∈ D l j, orbitShiftActual e Q basis β p t z j - r ∈ H l)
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
    (∀ l ∈ recv, ∀ x, (univ.filter fun a : J → A => x + orbitShiftRow e a ∈ bad l).card * q ≤
      Fintype.card (J → A)) ∧
    ∃ loci : L → Rows → J → Finset A,
      (∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ c) ∧
      (∀ l ∉ recv, ∀ x y, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
        x+y ∈ bad l → ∃ j, orbitShiftPair e j (x+y) ∈ loci l x j) := by
  intro q
  refine ⟨fun w x => orbitShiftArch e (arch w) x (shift w x) (pole w) (ω₁ w) (ω₂ w)
    (u w) (v w) (hu w) (hu' w) (hv w) (hv' w) (hC w) (hε w) (cu w) (cv w)
    hd (hsmall w) hP (perm w) (harch w x),fun l hl =>
    orbitShiftBallRate e Q basis β b p t row ht (H l) (hN l) (D l) (bad l) hd (hr l hl) (cover l),?_⟩
  choose loci hl ho using fun l x =>
    orbitShiftBallLoci e Q basis β b p t row ht x (H l) (hN l) (D l) (bad l) (cover l)
  exact ⟨loci,fun l h x => (hl l x).trans (hg l h),fun l _ => ho l⟩

end
#print axioms orbitShiftAll
end Q484.Height

